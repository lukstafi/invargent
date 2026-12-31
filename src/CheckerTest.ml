(** Tests of the independent checker.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2026
*)
open OUnit
open Defs
open Terms

let contains = Aux.contains

let with_iterations n k =
  let old = !SearchConfig.iterations_timeout in
  SearchConfig.iterations_timeout := n;
  Fun.protect ~finally:(fun () -> SearchConfig.iterations_timeout := old) k

(* The checker's verdict on the annotated program that inference returns,
   inferred as the command line does by default (integer target). *)
let verdict ?(iterations = !SearchConfig.iterations_timeout) source =
  with_iterations iterations (fun () ->
      Terms.reset_state ();
      Infer.reset_state ();
      let program = Parser.program Lexer.token (Lexing.from_string source) in
      try
        ignore (InvarGenTTest.infer_program program);
        None
      with Checker.Rejected {msg; loc; refuted; _} ->
        Some (refuted, Format.asprintf "%a: %s" Checker.pr_place loc msg))

(* Inference itself refuses [source], for the [expected] reason. *)
let refused ?(iterations = !SearchConfig.iterations_timeout) expected source () =
  with_iterations iterations (fun () ->
      let file = !Defs.current_file_name in
      Defs.current_file_name := "<inline source>";
      Fun.protect ~finally:(fun () -> Defs.current_file_name := file) @@ fun () ->
      InvarGenTTest.assert_rejected "inference refuses the program" expected (fun () ->
          Terms.reset_state ();
          Infer.reset_state ();
          let program = Parser.program Lexer.token (Lexing.from_string source) in
          ignore (InvarGenTTest.infer_program program)))

let fixture_source name =
  InvarGenTTest.input_file (InvarGenTTest.example_path name ^ ".gadt")

let replace_once text ~sub ~by =
  let n = String.length text and m = String.length sub in
  let rec find i =
    if i + m > n then failwith ("no " ^ sub)
    else if String.sub text i m = sub then i else find (i + 1) in
  let i = find 0 in
  String.sub text 0 i ^ by ^ String.sub text (i + m) (n - i - m)

(** Runs [k ()] with {!Smt.log} capturing the solver transcript, restores
    the previous log channel afterwards, and returns the result of [k ()]
    together with the logged lines. *)
let capture_solver_log k =
  let path = Filename.temp_file "invargent_smt_" ".smt2" in
  Fun.protect ~finally:(fun () -> if Sys.file_exists path then Sys.remove path) (fun () ->
      let res =
        Out_channel.with_open_text path (fun ch ->
            let saved = !Smt.log in
            Smt.log := Some ch;
            Fun.protect ~finally:(fun () -> Smt.log := saved) k) in
      res, String.split_on_char '\n' (InvarGenTTest.input_file path))

(** The lines of the solver session that [k ()] runs. *)
let solver_log_lines k = snd (capture_solver_log k)

(** Writes a mock SMT solver script answering [(echo "ready")], optional
    portfolio tactics ([default], [qsat], [qe]), optional plain [(check-sat)],
    and [(get-info :reason-unknown)], then invokes [f script] and cleans up. *)
let with_mock_solver ?(name="z3") ?plain ?(stall_reason=false)
    ?(default=("unknown", "(:reason-unknown \"incomplete\")")) ?qsat ?qe f =
  let dir = Filename.temp_dir "invargent_mock_smt_" "" in
  let script = Filename.concat dir name in
  Out_channel.with_open_text script (fun oc ->
      output_string oc
        "#!/bin/sh\n\
         last=\"\"\n\
         while IFS= read -r line; do\n\
           case \"$line\" in\n\
             '(echo \"ready\")') printf 'ready\\n' ;;\n";
      (* The emitter supplies the case arm's closing parenthesis. *)
      let emit pattern (status, reason) =
        Printf.fprintf oc "%s) last=%s; printf '%%s\\n' %s ;;\n"
          pattern (Filename.quote reason) (Filename.quote status) in
      if Option.is_some qsat || Option.is_some qe then
        emit "'(check-sat-using '*default*" default;
      Option.iter (emit "'(check-sat-using '*qsat*") qsat;
      Option.iter (emit "'(check-sat-using '*qe*") qe;
      Option.iter (emit "'(check-sat)'") plain;
      (* Keep the delay in the mock's own process. Killing a shell
         waiting for an external sleep would leave that child running. *)
      if stall_reason then
        output_string oc
          "    '(get-info :reason-unknown)')\n\
               printf '\\n(:reason-unknown '\n\
               exec python3 -c 'import sys, time; time.sleep(1); print(\"incomplete)\", flush=True); sys.stdin.readline()' ;;\n";
      output_string oc
        "    '(check-sat'*)\n\
               printf '(error \"unexpected check command: %s\")\\n' \"$line\" ;;\n\
             '(get-info :reason-unknown)') printf '%s\\n' \"$last\" ;;\n\
             '(exit)') exit 0 ;;\n\
           esac\n\
         done\n");
  Unix.chmod script 0o755;
  Fun.protect
    ~finally:(fun () ->
        if Sys.file_exists script then Sys.remove script;
        if Sys.file_exists dir then Unix.rmdir dir)
    (fun () -> f script)

(** Builders for hand-constructed [ILetRecVal] + [Letrec (..., Inferred)]
    programs whose unbound local scheme variables [Parser.finalize_program]
    would refuse. *)
let mk_inferred_letrec ?(loc = dummy_loc) ?(has_free = false) name scheme rhs body =
  Letrec (None, (scheme, has_free, Inferred), name, rhs, body, loc)

let mk_outer_letrec ?(loc = dummy_loc) ?(decls = []) ?(prov = Written) name scheme body =
  decls @ [ILetRecVal (None, name, body, scheme, [], no_choices, prov, loc)]

let refutes_scheme_equality program () =
  let at = TestFixtures.fixture_loc 3 in
  let eq = Eqty (ty_string, num (NumDefs.Cst (0, 1)), at) in
  let scheme = [], [eq], TCons (booltype, []) in
  let items = program (TestFixtures.fixture_loc 2) scheme in
  match Checker.check_program items with
  | () -> assert_failure "checker accepted an equality between a type and a number"
  | exception Checker.Rejected {refuted = true; msg; loc} ->
    assert_equal at loc;
    assert_equal ~printer:Fun.id
      "Checker: [refuted] Sort mismatch in equality: type vs num" msg

(** {2 Programs without inference} *)

(* An annotated program written directly: every [let rec], local ones
   included, carries its scheme. It isolates the checker from the search. *)
let rec texpr : uexpr -> texpr = function
  | Var (x, l) -> Var (x, l)
  | Num (i, l) -> Num (i, l)
  | String (s, l) -> String (s, l)
  | NumAdd (a, b, l) -> NumAdd (texpr a, texpr b, l)
  | NumCoef (c, a, l) -> NumCoef (c, texpr a, l)
  | Cons (k, args, l) -> Cons (k, List.map texpr args, l)
  | App (a, b, l) -> App (texpr a, texpr b, l)
  | Lam ((), cls, l) -> Lam (None, List.map clause cls, l)
  | ExLam (k, cls, l) -> ExLam (k, List.map clause cls, l)
  | Letrec (d, Some { scheme = ((vs, phi, ty) as sch); _ }, x, a, b, l) ->
    let free = VarSet.diff (VarSet.union (fvs_formula phi) (fvs_typ ty)) (vars_of_list vs) in
    Letrec (d, (sch, not (VarSet.is_empty free), Written), x, texpr a, texpr b, l)
  | Letrec (_, None, _, _, _, _) -> invalid_arg "CheckerTest.texpr: a local let rec without its type"
  | Letin (d, p, a, b, l) -> Letin (d, p, texpr a, texpr b, l)
  | AssertFalse l -> AssertFalse l
  | Hole (k, l) -> Hole (k, l)
  | RuntimeFailure (e, l) -> RuntimeFailure (texpr e, l)
  | AssertLeq (a, b, c, l) -> AssertLeq (texpr a, texpr b, texpr c, l)
  | AssertEqty (a, b, c, l) -> AssertEqty (texpr a, texpr b, texpr c, l)
and clause (p, guards, e) =
  p, List.map (fun (a, b) -> texpr a, texpr b) guards, texpr e

(* Each definition gets [no_choices], which leaves [choices.opened] empty.
   A program that opens existential packages needs [opened] populated on its
   definitions, as [with_fixture_openings] does. *)
let annotated ?(normalize=false) source =
  Terms.reset_state ();
  Infer.reset_state ();
  let program = Parser.program Lexer.token (Lexing.from_string source) in
  (* Normalization gives each written package its constructor application. *)
  let program = if normalize then List.map snd (Infer.normalize_program program) else program in
  List.map (function
      | OrderDecl (d, chains, l) -> IOrderDecl (d, chains, l)
      | LatticeDecl (d, chains, l) -> ILatticeDecl (d, chains, l)
      | TypConstr (d, n, sorts, inv, l) -> ITypConstr (d, n, sorts, inv, l)
      | PrimTyp (d, n, sorts, ext, l) -> IPrimTyp (d, n, sorts, ext, l)
      | ValConstr (d, name, vs, phi, args, c_n, c_args, l) ->
        IValConstr (d, name, vs, phi, args, c_n,
                    List.map (fun v -> TVar v) c_args, Written, l)
      | PrimVal (d, x, sch, ext, l) -> IPrimVal (d, x, sch, ext, l)
      | LetRecVal (d, x, e, Some { scheme = sch; _ }, tests, l) ->
        ILetRecVal (d, x, texpr e, sch, List.map texpr tests, no_choices, Written, l)
      | _ -> invalid_arg "CheckerTest.annotated: a definition without its type")
    program

let single_use_loc target items =
  let rec collect acc = function
    | Var (x, loc) -> if x = target then loc :: acc else acc
    | Cons (k, args, loc) ->
      let acc = if cns_str k = target then loc :: acc else acc in
      List.fold_left collect acc args
    | Num _ | String _ | AssertFalse _ | Hole _ -> acc
    | NumAdd (a, b, _) | App (a, b, _) | Letin (_, _, a, b, _)
    | Letrec (_, _, _, a, b, _) -> collect (collect acc a) b
    | NumCoef (_, a, _) | RuntimeFailure (a, _) -> collect acc a
    | Lam (_, cls, _) | ExLam (_, cls, _) ->
      List.fold_left (fun acc (_, gs, e) ->
          let acc = List.fold_left (fun acc (a, b) -> collect (collect acc a) b) acc gs in
          collect acc e) acc cls
    | AssertLeq (a, b, c, _) | AssertEqty (a, b, c, _) ->
      collect (collect (collect acc a) b) c in
  let locs = List.fold_left (fun acc -> function
      | ILetRecVal (_, _, e, _, _, _, _, _)
      | ILetVal (_, _, e, _, _, _, _, _) -> collect acc e
      | _ -> acc) [] items in
  match locs with
  | [loc] -> loc
  | _ -> assert_failure (Printf.sprintf "expected one use of %s, found %d"
                           target (List.length locs))

(* Mirror [record_decls] in [Infer.infer_prog] for hand-annotated items and
   attach [Infer.solved_index_witnesses] to each [ILetRecVal], returning the
   updated items together with all emitted call witnesses. *)
let attach_solved_index_witnesses ?on_guarded_trial items =
  let saved_ord = OrderDefs.current_order () in
  let saved_lat = LatticeDefs.current_lattice () in
  Fun.protect
    ~finally:(fun () ->
        OrderDefs.set_order saved_ord;
        LatticeDefs.set_lattice saved_lat)
    (fun () ->
        let typ_sorts = Hashtbl.create 16 in
        let cns_table = Hashtbl.create 16 in
        Hashtbl.replace cns_table (CNam "True") ([], [], [], booltype, []);
        Hashtbl.replace cns_table (CNam "False") ([], [], [], booltype, []);
        let gamma = ref [] in
        let lat = ref LatticeDefs.empty_poset in
        let all_uses = ref [] in
        let items' = List.map (function
            | IOrderDecl (_, chains, _) as item ->
              (match OrderDefs.build_poset chains with
               | Ok poset -> OrderDefs.set_order poset
               | Error msg -> assert_failure msg);
              item
            | ILatticeDecl (_, chains, _) as item ->
              (match LatticeDefs.extend_poset !lat chains with
               | Ok poset -> lat := poset; LatticeDefs.set_lattice poset
               | Error msg -> assert_failure msg);
              item
            | (ITypConstr (_, c, sorts, _, _) | IPrimTyp (_, c, sorts, _, _)) as item ->
              Hashtbl.replace typ_sorts c sorts;
              item
            | IValConstr (_, k, vs, phi, args, c_n, c_args, _, _) as item ->
              Hashtbl.replace cns_table k (vs, phi, args, c_n, c_args);
              item
            | IPrimVal (_, x, sch, _, _) as item ->
              gamma := (x, sch) :: !gamma;
              item
            | ILetRecVal (d, x, e, sch, tests, ch, prov, loc) ->
              let gamma_item = (x, sch) :: !gamma in
              let ch' = Infer.solved_index_witnesses ?on_guarded_trial
                  ~typ_sorts ~cns_table ~extra_items:[] ~gamma:gamma_item
                  ~elim_extypes:ch.opened ~pkg_ws:ch.packages ~scheme:sch ~e ~tests () in
              all_uses := !all_uses @ ch'.uses;
              gamma := gamma_item;
              ILetRecVal (d, x, e, sch, tests, ch', prov, loc)
            | item -> item) items in
        items', !all_uses)

(* The checker refutes the written scheme of [source], and its message
   names each of [branches]. *)
let refutes ?normalize source branches () =
  match Checker.check_program (annotated ?normalize source) with
  | () -> assert_failure "the checker accepted the written scheme"
  | exception Checker.Rejected {refuted = false; msg; _} ->
    assert_failure ("the checker could not decide:\n" ^ msg)
  | exception Checker.Rejected {refuted = true; msg; loc} ->
    let msg = Format.asprintf "%a: %s" Checker.pr_place loc msg in
    List.iter (fun branch ->
        assert_bool (Printf.sprintf "the message names %s:\n%s" branch msg)
          (contains msg branch))
      branches

(* A value bound before a match cannot take a type index the match
   introduces later: the index of [x] would depend on [n]. *)
let quantifier_order = {|
datatype T : int
datatype Boxed
datacons Box : ∀k. Integer k ⟶ Boxed
external tag : ∀k. T k = "tag"
external use : ∀k. T k → Integer k → Bool = "use"
let rec early : Boxed → Bool = let x = tag in function Box n -> use x n
|}

let quantifier_order_ok = {|
datatype T : int
datatype Boxed
datacons Box : ∀k. Integer k ⟶ Boxed
external tag : ∀k. T k = "tag"
external use : ∀k. T k → Integer k → Bool = "use"
let rec late : Boxed → Bool = function Box n -> let x = tag in use x n
|}

(** {2 Datatype invariants (#37)} *)

(* The checker's verdict on an annotated program: [None] when it accepts,
   otherwise whether it refutes, and the message. *)
let annotated_verdict source =
  try Checker.check_program (annotated source); None
  with Checker.Rejected {msg; refuted; _} -> Some (refuted, msg)

let accepts_annotated source () =
  match annotated_verdict source with
  | None -> ()
  | Some (_, msg) -> assert_failure msg

let refutes_annotated source requirement () =
  match annotated_verdict source with
  | None -> assert_failure "the checker accepted the program"
  | Some (false, msg) -> assert_failure ("the checker could not decide:\n" ^ msg)
  | Some (true, msg) ->
    assert_bool (Printf.sprintf "the message names %s:\n%s" requirement msg)
      (contains msg requirement)

(* [LCons] requires [0 ≤ n + k - 1] at the recursive call: [l]'s index is
   nonnegative only by the invariant of List. *)
let invariant_append = {|
datatype List : type * int
datacons LNil : ∀a. List(a, 0)
datacons LCons : ∀n, a [0 ≤ n]. a * List(a, n) ⟶ List(a, n+1)
let rec append : ∀k, n, a. List (a, k) → List (a, n) → List (a, n + k) =
  function LNil -> (fun l -> l)
  | LCons (x, xs) -> (fun l -> LCons (x, append xs l))
|}

(* Cargo's invariant follows in the second round, from Packet's. *)
let invariant_cargo = {|
datatype Packet : int
datacons Pack : ∀n[0≤n]. Integer n ⟶ Packet n
datatype Cargo : int
datacons Load : ∀n. Packet n ⟶ Cargo n
external consume : ∀n[0≤n]. Cargo n → Bool = "fun _ -> true"
let rec unpack : ∀n. Cargo n → Bool = fun x -> consume x
|}

(* Successors of a tower would keep its index nonnegative only if their
   field had it already; the cyclic value has every index. *)
let invariant_tower = {|
datatype Tower : int
datacons Floor : Tower 0
datacons Step : ∀n. Tower n ⟶ Tower (n+1)
let rec spiral : ∀n. Tower n = Step spiral
external nonnegative : ∀n[0≤n]. Tower n → Integer n → Bool = "fun _ _ -> true"
let rec use : ∀n. Tower n → Integer n → Bool = fun tower n -> nonnegative tower n
|}

(* Only externals make a datatype without constructors. *)
let invariant_phantom = {|
datatype Phantom : int
external need : ∀k[0≤k]. Phantom k → Bool = "fun _ -> true"
let rec f : ∀k. Phantom k → Bool = fun p -> need p
|}

(* A function on cargo is not cargo. *)
let invariant_domain = {|
datatype Packet : int
datacons Pack : ∀n[0≤n]. Integer n ⟶ Packet n
datatype Cargo : int
datacons Load : ∀n. Packet n ⟶ Cargo n
external need : ∀n[0≤n]. (Cargo n → Bool) → Bool = "fun _ -> true"
let rec g : ∀n. (Cargo n → Bool) → Bool = fun h -> need h
|}

(* A literal is a number that no constructor builds. *)
let invariant_literal = {|
let rec bad : Integer (-1) → Bool = fun _ -> assert false
|}

(* A recursive value is not yet built inside its own definition. *)
let invariant_knot = {|
datatype D : int
datacons K : ∀n[0≤n]. D n ⟶ D n
let rec d : ∀n. D n = K d
|}

let match_knot = {|
datatype D : int
datacons K : ∀n[0≤n]. D n ⟶ D n
let rec d : ∀n. D n = let result = match d with x -> K x in result
|}

(* Only the outer index changes whether the guarded assertion is reachable. *)
let guarded_cascade index = Printf.sprintf {|
datatype Tag : int
datacons Zero : Tag 0
datacons One : Tag 1
let rec f : Tag %d → Integer 0 → Bool =
  function
  | Zero -> (function k when 0 <= k -> assert false)
  | One -> (fun _ -> True)
|} index

(** {2 The reproductions of the unsound acceptances} *)

(* #6: a reachable arm erased to [assert false]. *)
let erased_guard = {|
external let need : ∀i,k[min(k, i) ≤ 0 ∧ 1 ≤ k]. Integer i → Integer i = "fun i -> i"
let f = fun s -> let y = need s in (match y with m when 1 <= m -> 0 | _ -> True)
let bad = f 1
|}

(* #7: min/max requirements linking a parameter to an instance index. *)
let dropped_extremum = {|
external let need : ∀i,k[min(k, i) ≤ 0 ∧ 1 ≤ k]. Integer i → Bool = "fun i -> assert (i <= 0); true"
let f = fun s -> need s
let bad = f 1
|}

let dropped_pattern_extremum = {|
datatype Hidden
datacons Wrap : ∀n. Integer n ⟶ Hidden
external let need : ∀i,k[min(k, i) ≤ 0 ∧ 1 ≤ k]. Integer i → Bool = "fun i -> assert (i <= 0); true"
let f = function Wrap x -> need x
let bad = f (Wrap 1)
|}

let dropped_max = {|
datatype Phantom : int
external let mk : ∀k [k ≤ 5]. Integer 0 → Phantom k = "fun _ -> Obj.magic 0"
external let use : ∀i, k [i ≤ max (k, 3)]. Integer i → Phantom k → Bool = "fun a _ -> assert (a <= 5); true"
let rec f = fun a -> use a (mk 0)
test (f 100)
|}

let written_postcondition = {|
datatype Nat
datacons Z : Nat
datacons S : Nat ⟶ Nat

let run : ∀k[0≤k ∧ k≤2]. Nat → ∃l,m[m=max(k + -1, 1 + -k) ∧ l≤m]. Integer l =
  efunction
  | Z -> 1
  | S d -> 1
|}

let postcondition_guard = {|
datatype Nat
datacons Z : Nat
datacons S : Nat ⟶ Nat

external let observe : ∀i. Integer i → Bool = "fun v -> print_endline (string_of_int v); v = 0"
let rec run : ∀k[0≤k ∧ k≤2]. Nat → ∃l,m[m=max(k + -1, 1 + -k) ∧ l≤m]. Integer l =
  efunction
  | Z -> 1
  | S d -> let prior = run d in
           (match prior with r when 1 <= r -> True | _ -> 0)
test (let q = run (S (S Z)) in observe q)
|}

(* Written schemes for the checker alone: each one drops the requirement
   that inference now refuses to drop. *)
let erased_guard_written = {|
external let need : ∀i,k[min(k, i) ≤ 0 ∧ 1 ≤ k]. Integer i → Integer i = "fun i -> i"
let rec f : ∀n. Integer n → Integer 0 =
  fun s -> let y = need s in (match y with m when 1 <= m -> 0 | _ -> assert false)
|}

let extremum_written = {|
external let need : ∀i,k[min(k, i) ≤ 0 ∧ 1 ≤ k]. Integer i → Bool = "fun i -> assert (i <= 0); true"
let rec f : ∀n. Integer n → Bool = fun s -> need s
|}

let pattern_extremum_written = {|
datatype Hidden
datacons Wrap : ∀n. Integer n ⟶ Hidden
external let need : ∀i,k[min(k, i) ≤ 0 ∧ 1 ≤ k]. Integer i → Bool = "fun i -> assert (i <= 0); true"
let rec f : Hidden → Bool = function Wrap x -> need x
|}

let max_written = {|
datatype Phantom : int
external let mk : ∀k [k ≤ 5]. Integer 0 → Phantom k = "fun _ -> Obj.magic 0"
external let use : ∀i, k [i ≤ max (k, 3)]. Integer i → Phantom k → Bool = "fun a _ -> assert (a <= 5); true"
let rec f : ∀n. Integer n → Bool = fun a -> use a (mk 0)
|}

(* A toplevel pattern that opens a hidden type must not export it. *)
let escaping_hidden_type = {|
datatype Hid
datacons Hid : ∀a. a ⟶ Hid
let Hid y = Hid "ok"
|}

(* The packed field keeps the order sort of its hidden index. *)
let hidden_order_index = {|
datatype Order : order
datatype Rank
datacons Rank : ∀o. Order o ⟶ Rank
external let rank : Rank = "assert false"
let Rank r = rank
|}

(* The annotation inference published for [escaping_hidden_type] before
   #40: the definition at type Hid, and y at type ∀a. a. *)
let escaped_hidden_type () =
  let hid = CNam "Hid" and a = VNam (Type_sort, "a") in
  annotated "datatype Hid\ndatacons Hid : ∀a. a ⟶ Hid\n"
  @ [ILetVal (None, PCons (hid, [PVar ("y", dummy_loc)], dummy_loc),
              Cons (hid, [String ("ok", dummy_loc)], dummy_loc),
              ([], [], TCons (hid, [])), ["y", ([a], [], TVar a)], no_choices,
              Inferred, dummy_loc)]

(** {2 The search's witnesses} *)

(* A scheme with a hidden index [m], which must cover [|n|]. *)
let hidden_index = {|
datatype P : int
datacons Mk : ∀n. P n
let rec p : ∀n,m[n ≤ m ∧ -n ≤ m]. P n = Mk
let rec q : ∀k. P k = p
|}

let num_v name =
  let sort = if String.contains (var_letters Num_sort) name.[0] then Num_sort else Int_sort in
  VNam (sort, name)

(* Give the use of a variable that is the whole body of [name] the
   witnesses [ws] with placeholders [refs]. *)
let with_use name ws refs items =
  List.map (function
      | ILetRecVal (d, x, (Var (y, l) as e), sch, tests, ch, prov, lc) when x = name ->
        ILetRecVal (d, x, e, sch, tests, {ch with uses = [(y, l), (ws, refs)]}, prov, lc)
      | item -> item) items

(* Shared checker verdict and quantified-query counter collection. *)
let counted_with ~with_place items =
  let before = Checker.stats.Checker.quantified in
  let verdict =
    try Checker.check_program items; None
    with Checker.Rejected {msg; refuted; loc} ->
      let text =
        if with_place then Format.asprintf "%a: %s" Checker.pr_place loc msg
        else msg in
      Some (refuted, text) in
  verdict, Checker.stats.Checker.quantified - before

(* The checker's verdict with its formatted source place, and how many queries
   kept a quantifier. *)
let counted_placed items = counted_with ~with_place:true items

(* The checker's verdict, and how many queries kept a quantifier. *)
let counted items = counted_with ~with_place:false items

(* Attach a supplied recursive package opening at [prior] on [run], omitting
   trailing client tests as the hand-written key checks do. *)
let rec find_prior_binding = function
  | Letin (_, (PVar ("prior",_) as p), _, _, _) -> Some p
  | Lam (_, arms, _) | ExLam (_, arms, _) ->
    List.find_map (fun (_,_,e) -> find_prior_binding e) arms
  | _ -> None

let with_prior_key ?(attach_key=true) source make =
  let items = annotated ~normalize:true source in
  List.map (function
      | ILetRecVal (d, "run", e, (_,_,ty as sch), _, ch, prov, lc) ->
        let p = match find_prior_binding e with
          | Some p -> p | None -> assert_failure "no opening of prior" in
        let opened = match return_type ty with
          | TCons (Extype i,_) -> [p,Some i]
          | _ -> assert_failure "run does not return a package" in
        let packages = if attach_key then [p,make p] else [] in
        ILetRecVal (d, "run", e, sch, [], {ch with opened; packages}, prov, lc)
      | item -> item) items

(* The witness [m = |n|] at the use of [p] in [q]. *)
let abs_witness = [{wvar = num_v "m"; wdef = WAbs (NumDefs.Lin (1, 1, num_v "u"))}]
let abs_refs = [num_v "u", WScheme (num_v "n")]

(* Inference as [verdict] runs it, returning the annotated program. *)
let infer_text ?(num_abduction_timeout = !GuardBudget.abd_timeout_count) ~file source =
  let saved = !GuardBudget.abd_timeout_count in
  GuardBudget.abd_timeout_count := num_abduction_timeout;
  Fun.protect ~finally:(fun () -> GuardBudget.abd_timeout_count := saved) @@ fun () ->
  Terms.reset_state ();
  Infer.reset_state ();
  Defs.current_file_name := file;
  let program = Parser.program Lexer.token (Lexing.from_string source) in
  snd (InvarGenTTest.infer_program ~check:false program)

let infer_source ?num_abduction_timeout source =
  infer_text ?num_abduction_timeout ~file:"<inline source>" source

let infer_example ?num_abduction_timeout name =
  let path = TestFixtures.example_path name ^ ".gadt" in
  let source = In_channel.with_open_bin path In_channel.input_all in
  infer_text ?num_abduction_timeout ~file:path source

let refuted_by_witness what items =
  match counted items with
  | None, _ -> assert_failure ("the checker accepted " ^ what)
  | Some (refuted, msg), _ ->
    assert_bool msg refuted;
    assert_bool msg (contains msg "witness")

(* The checker refuses a hole as incomplete, at the hole (#432). The
   [filled] twin of each program is accepted, so only the hole is refused. *)
let refuses_hole ?(normalize = false) ~filled source () =
  Checker.check_program (annotated ~normalize filled);
  let index = String.index source '?' in
  let line = 1 + List.length (List.filter (( = ) '\n')
                                (List.init index (String.get source))) in
  let col = index - (try String.rindex_from source index '\n' + 1 with Not_found -> 0) in
  match Checker.check_program (annotated ~normalize source) with
  | () -> assert_failure "the checker accepted a program with a hole"
  | exception Checker.Rejected {msg; loc; refuted} ->
    assert_bool ("the refusal names the hole:\n" ^ msg) (contains msg Checker.hole_msg);
    assert_bool "a hole is a definite refusal" refuted;
    assert_equal ~printer:(fun (l, c) -> Printf.sprintf "%d:%d" l c) (line, col)
      (loc.beg_pos.pos_lnum, loc.beg_pos.pos_cnum - loc.beg_pos.pos_bol)

let hole_reached = {|
let rec f : ∀n. Integer n → Integer n = fun x -> ?
|}

(* [gen] skips the continuation of a [let] over [assert false]; the arm of
   [B] is unreachable, so nothing else is refused. *)
let hole_skipped = {|
datatype T : int
datacons A : T 0
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
let rec f : T 0 → Integer 0 = function
  | A -> 0
  | B _ -> let y = assert false in ?
|}

let split_reached = {|
let rec f : Bool → Bool = fun b -> match b with ?
|}

let split_skipped = {|
datatype T : int
datacons A : T 0
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
let rec f : T 0 → Bool → Integer 0 = fun t b ->
  match t with
  | A -> 0
  | B _ -> let y = assert false in match b with ?
|}

let guarded_witness_tests =
  let witnessed constructor count source =
    let items, uses = attach_solved_index_witnesses (annotated source) in
    assert_equal ~msg:(constructor ^ " sites with witnesses") ~printer:string_of_int count
      (List.length (List.filter (fun ((k, _), _) -> k = constructor) uses));
    items in
  let check count source () =
    refutes_annotated source "lattice existential requires a term witness" ();
    Checker.check_program (witnessed "MkC" count source) in
  (* Each arm alone seeds A or B. Neither seed satisfies the other arm. *)
  let two_arms constants bindings req_a req_b =
    let consume name req = Printf.sprintf {|
external let %s :
  ∀e1, e2, e3, e4, e5, e6, f[%s].
  Cap e1 → Cap e2 → Cap e3 → Cap e4 → Cap e5 → Cap e6 → Cap f → Bool =
  "fun _ _ _ _ _ _ _ -> true"
|} name req in
    Printf.sprintf {|
lattice %s
datatype Cap : lattice
datacons MkC : ∀e. Cap e
datacons GateA : ∀e, f[e ≤ f ∧ A ≤ f]. Cap f ⟶ Cap e
datacons GateB : ∀e, f[e ≤ f ∧ B ≤ f]. Cap f ⟶ Cap e
%s%s
let rec check_gate : Bool → Bool = fun _ ->
  %s
  match v1 with
  | GateA y -> use_a v1 v2 v3 v4 v5 v6 y
  | GateB y -> use_b v1 v2 v3 v4 v5 v6 y
  | MkC -> True
|} constants (consume "use_a" req_a) (consume "use_b" req_b)
      (String.concat " " (List.map (Printf.sprintf "let v%d = MkC in") bindings)) in
  let join c = c ^ " ⊔ e2 ⊔ e3 ⊔ e4 ⊔ e5 ⊔ e6 ≤ e1" in
  let meet c = c ^ " ≤ e1 ⊓ e2 ⊓ e3 ⊓ e4 ⊓ e5 ⊓ e6" in
  let forward = [1; 2; 3; 4; 5; 6] in
  let reverse = List.rev forward in
  let case label constants bindings req =
    label >:: check 6 (two_arms constants bindings (req "A") (req "B")) in
  "#759: bounds before guarded witness search" >::: [
    "all-bottom skips the rest of the candidate pool" >:: (fun () ->
        (* Gate gives x ≤ f. The arm needs x = y, so one trial per
           variable suffices even with unused constants in the pool. *)
        let source = {|
lattice A, B, C, D
datatype Cap : lattice
datacons MkC : ∀e. Cap e
datacons Gate : ∀e, f[e ≤ f]. Cap f ⟶ Cap e
external let same : ∀e, g[e = g]. Cap e → Cap g → Bool = "fun _ _ -> true"
let rec check_gate : Bool → Bool = fun _ ->
  let x = MkC in let y = MkC in
  match x with
  | Gate _ -> same x y
  | MkC -> True
|} in
        let trials = ref [] in
        let items, uses = attach_solved_index_witnesses (annotated source)
            ~on_guarded_trial:(fun v -> trials := v :: !trials) in
        let defs = List.filter_map (function
            | (("MkC", _), ([w], _)) -> Some w.wdef
            | _ -> None) uses in
        let bottom = WEq (Alien (Lattice_term LatticeDefs.Bot)) in
        assert_equal [bottom; bottom] defs;
        assert_equal ~printer:string_of_int 2 (List.length !trials);
        assert_equal ~printer:string_of_int 2 (VarSet.cardinal (vars_of_list !trials));
        Checker.check_program items);
    case "meet" "A, B, C" forward meet;
    case "meet with extra candidate" "A, B, C, D" forward meet;
    case "meet with extra candidate reversed" "A, B, C, D" reverse meet;
    "join" >::: List.init 6 (fun i ->
        let bindings = List.init 6 (fun j -> (i + j) mod 6 + 1) in
        let position = List.find_index ((=) 1) bindings |> Option.get |> succ in
        case (Printf.sprintf "v1 at position %d" position) "A, B, C, D" bindings join);
    case "join reversed" "A, B, C, D" reverse join;
    "incompatible live arms" >:: (fun () ->
        let src = two_arms "A, B" forward (join "A" ^ " ∧ e1 ≤ A") (join "B") in
        match Checker.check_program (witnessed "MkC" 0 src) with
        | () -> assert_failure "accepted incompatible arms"
        | exception Checker.Rejected {refuted = true; msg; _} ->
          assert_bool msg (contains msg "requirement of use_a" && contains msg "requirement of use_b")
        | exception Checker.Rejected {msg; _} -> assert_failure msg);
    (* The bound on y applies only if the choice for x makes Gate reachable. *)
    "avoidable arm" >:: check 2 {|
lattice A, B
datatype Cap : lattice
datacons MkC : ∀e. Cap e
datacons Gate : ∀e[e ≤ A]. Cap e
external let impossible : ∀e[B ≤ e ∧ e ≤ A]. Cap e → Bool = "fun _ -> true"
let rec check_gate : Bool → Bool = fun _ ->
  let x = MkC in let y = MkC in
  match x with
  | Gate -> impossible y
  | MkC -> True
|};
    "avoidable order arm" >:: (fun () ->
        let src = {|
order A, B
datatype Level : order
datacons MkL : ∀o. Level o
datacons Gate : ∀o[A ≤ o]. Level o
external let impossible : ∀o[B ≤ o ∧ o ≤ A]. Level o → Bool = "fun _ -> true"
let rec check_gate : Bool → Bool = fun _ ->
  let x = MkL in let y = MkL in
  match x with
  | Gate -> impossible y
  | MkL -> True
|} in
        refutes_annotated src "order existential requires a term witness" ();
        Checker.check_program (witnessed "MkL" 2 src));
  ]

let oversized_product_tests =
  let open TestFixtures.Oversized_guard in
  (* The bounds force the first factor to zero without binding its indices.
     Dropping the equation would admit every lower bound on k. *)
  let call lower =
    let sum = String.concat " + " ns in
    Printf.sprintf {|
external let need : ∀k, %s[k = %s ∧ 0 ≤ %s ∧ %s ≤ 0 ∧ %d ≤ k]. () → () = "fun () -> ()"
let rec call : () → () = fun () -> need ()
|} vars prod sum sum lower in
  "#873: oversized integer equalities" >::: [
    "guarded identity" >:: (fun () ->
        let source = identity guard 0 in
        let lines = solver_log_lines (fun () -> Checker.check_program (annotated source)) in
        assert_bool "solver received a product of sums"
          (List.exists (fun line -> contains line "(* (+ ") lines);
        assert_equal None (verdict source));
    "wrong result" >:: refutes (identity guard 1) ["does not follow (type)"; "large_guard"];
    "missing guard" >:: refutes (identity "" 0) ["does not follow (type)"; "large_guard"];
    "existential factors" >:: accepts_annotated (call 0);
    "impossible lower bound" >:: refutes_annotated (call 1) "requirement of need";
    "a later binding enables a direct witness" >:: (fun () ->
        let open NumDefs in
        let ns, ms, prod = TestFixtures.make_int_prod_term "n" "m" 65 in
        let j = VNam (Int_sort, "j") and k = VNam (Int_sort, "k") in
        let n = List.hd ns in
        let product = hvsubst_term (VarMap.singleton n j) prod in
        let eq = a_num (Eq (Checker.lin k, product, dummy_loc)) in
        let leaf = Checker.mk_leaf eq and flex = vars_of_list [k; j] in
        let remaining, sb, leaves = Checker.one_point flex [leaf] in
        assert_bool "both indices stay flexible" (VarSet.equal flex remaining);
        assert_bool "no dependent substitution" (VarMap.is_empty sb);
        assert_equal [leaf] leaves;
        assert_equal None (Checker.hoistable_var flex leaf);
        let bound i t = a_num (Leq (Cst (i, 1), t, dummy_loc)) in
        let ctx = {Checker.item = "late"; arm = None} in
        let items lower =
          let bind = a_num (Eq (Checker.lin j, Checker.lin n, dummy_loc)) in
          let body = Checker.leaves ctx "product bound" [eq; bind; bound lower (Checker.lin k)] in
          ["late", Checker.all (ns @ ms) (Checker.imp [bound 0 prod] (Checker.ex [k; j] body))] in
        let valid = items 0 in
        (match Checker.obligations_of valid with
         | [{goal; _}] -> assert_bool "expected both indices eliminated" (not (Checker.quantified goal))
         | _ -> assert_failure "expected one product bound");
        Checker.check_items valid;
        match Checker.check_items (items 1) with
        | () -> assert_failure "accepted a positive lower bound at zero"
        | exception Checker.Rejected {refuted; msg; _} ->
          assert_bool msg (refuted && contains msg "product bound"));
  ]

let tests = "Checker" >::: [
    "#432: Checker.gen refuses a hole it reaches" >::
    refuses_hole ~filled:{|
let rec f : ∀n. Integer n → Integer n = fun x -> x
|} hole_reached;
    "#432: a hole in a skipped continuation is refused" >::
    refuses_hole ~filled:{|
datatype T : int
datacons A : T 0
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
let rec f : T 0 → Integer 0 = function
  | A -> 0
  | B _ -> let y = assert false in 0
|} hole_skipped;
    "#432: Checker.gen refuses a split it reaches" >::
    refuses_hole ~filled:{|
let rec f : Bool → Bool = fun b -> match b with | True -> True | False -> False
|} split_reached;
    "#432: a split in a skipped continuation is refused" >::
    refuses_hole ~filled:{|
datatype T : int
datacons A : T 0
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
let rec f : T 0 → Bool → Integer 0 = fun t b ->
  match t with
  | A -> 0
  | B _ -> let y = assert false in 0
|} split_skipped;
    "#678: Checker.gen refuses function ? and efunction ? it reaches" >:: (fun () ->
        refuses_hole
          ~filled:{|
let rec f : Bool → Bool = function | True -> True | False -> False
|}
          {|
let rec f : Bool → Bool = function ?
|} ();
        refuses_hole ~normalize:true
          ~filled:{|
let rec f : Bool → ∃k[0 ≤ k]. Integer k = efunction | True -> 0 | False -> 1
|}
          {|
let rec f : Bool → ∃k[0 ≤ k]. Integer k = efunction ?
|} ());
    "#678: function ? and efunction ? in a skipped continuation are refused" >:: (fun () ->
        refuses_hole
          ~filled:{|
datatype T : int
datacons A : T 0
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
let rec f : T 0 → Bool → Integer 0 = fun t ->
  match t with
  | A -> (function | True -> 0 | False -> 0)
  | B _ -> let y = assert false in (function | True -> 0 | False -> 0)
|}
          {|
datatype T : int
datacons A : T 0
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
let rec f : T 0 → Bool → Integer 0 = fun t ->
  match t with
  | A -> (function | True -> 0 | False -> 0)
  | B _ -> let y = assert false in function ?
|} ();
        refuses_hole ~normalize:true
          ~filled:{|
datatype T : int
datacons A : T 0
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
let rec f : T 0 → Bool → ∃k[0 ≤ k]. Integer k = fun t ->
  match t with
  | A -> (efunction | True -> 0 | False -> 0)
  | B _ -> let y = assert false in (efunction | True -> 0 | False -> 0)
|}
          {|
datatype T : int
datacons A : T 0
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
let rec f : T 0 → Bool → ∃k[0 ≤ k]. Integer k = fun t ->
  match t with
  | A -> (efunction | True -> 0 | False -> 0)
  | B _ -> let y = assert false in efunction ?
|} ());
    "#679: Checker.gen refuses ?[name] field splits it reaches" >:: (fun () ->
        refuses_hole
          ~filled:{|
let rec f : (Bool, Bool) → Bool = function | (b, x) -> b
|}
          {|
let rec f : (Bool, Bool) → Bool = function | (b, x) -> ?[b]
|} ();
        refuses_hole ~normalize:true
          ~filled:{|
let rec f : (Bool, Bool) → ∃k[0 ≤ k]. Integer k = efunction | (b, x) -> 0
|}
          {|
let rec f : (Bool, Bool) → ∃k[0 ≤ k]. Integer k = efunction | (b, x) -> ?[b]
|} ());
    "#679: ?[name] field splits in a skipped continuation are refused" >:: (fun () ->
        refuses_hole
          ~filled:{|
datatype T : int
datacons A : T 0
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
let rec f : T 0 → (Bool, Bool) → Integer 0 = fun t p ->
  match t with
  | A -> 0
  | B _ -> let y = assert false in (match p with | (b, x) -> 0)
|}
          {|
datatype T : int
datacons A : T 0
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
let rec f : T 0 → (Bool, Bool) → Integer 0 = fun t p ->
  match t with
  | A -> 0
  | B _ -> let y = assert false in (match p with | (b, x) -> ?[b])
|} ();
        refuses_hole ~normalize:true
          ~filled:{|
datatype T : int
datacons A : T 0
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
let rec f : T 0 → (Bool, Bool) → ∃k[0 ≤ k]. Integer k = fun t p ->
  ematch t with
  | A -> 0
  | B _ -> let y = assert false in (ematch p with | (b, x) -> 0)
|}
          {|
datatype T : int
datacons A : T 0
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
let rec f : T 0 → (Bool, Bool) → ∃k[0 ≤ k]. Integer k = fun t p ->
  ematch t with
  | A -> 0
  | B _ -> let y = assert false in (ematch p with | (b, x) -> ?[b])
|} ());
    "#432 guard: Checker.gen refuses if ?, eif ?, and when ? it reaches" >:: (fun () ->
        refuses_hole
          ~filled:{|
let rec f : ∀m, n, k[k=max (m, n)]. Integer m → Integer n → Integer k =
  fun a b -> if b <= a then a else b
|}
          {|
let rec f : ∀m, n, k[k=max (m, n)]. Integer m → Integer n → Integer k =
  fun a b -> if ? then a else b
|} ();
        refuses_hole ~normalize:true
          ~filled:{|
let rec f : ∀m, n. Integer m → Integer n → ∃k[k=max (m, n)]. Integer k =
  fun a b -> eif b <= a then a else b
|}
          {|
let rec f : ∀m, n. Integer m → Integer n → ∃k[k=max (m, n)]. Integer k =
  fun a b -> eif ? then a else b
|} ();
        refuses_hole
          ~filled:{|
let rec f : ∀n. Integer n → Integer 0 = function
  | x when 0 <= x -> 0
  | _ -> 0
|}
          {|
let rec f : ∀n. Integer n → Integer 0 = function
  | x when ? -> 0
  | _ -> 0
|} ());
    "#432 guard: if ?, eif ?, and when ? in a skipped continuation are refused" >:: (fun () ->
        let filled = {|
datatype T : int
datacons A : T 0
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
let rec f : T 0 → Integer 0 → Integer 0 = fun t x ->
  match t with
  | A -> 0
  | B _ -> let y = assert false in 0
|} in
        refuses_hole ~filled {|
datatype T : int
datacons A : T 0
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
let rec f : T 0 → Integer 0 → Integer 0 = fun t x ->
  match t with
  | A -> 0
  | B _ -> let y = assert false in if ? then x else 0
|} ();
        refuses_hole ~filled {|
datatype T : int
datacons A : T 0
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
let rec f : T 0 → Integer 0 → Integer 0 = fun t x ->
  match t with
  | A -> 0
  | B _ -> let y = assert false in eif ? then x else 0
|} ();
        refuses_hole ~filled {|
datatype T : int
datacons A : T 0
datacons B : ∀k[1 ≤ k]. Integer k ⟶ T k
let rec f : T 0 → Integer 0 → Integer 0 = fun t x ->
  match t with
  | A -> 0
  | B _ -> let y = assert false in (match x with | z when ? -> z | _ -> 0)
|} ());
    "a native index outside a guard still ranges over integers" >:: (fun () ->
        let source name = Printf.sprintf {|
datatype Box : num
external let need : ∀%s[%s <= 0]. Box %s → Bool = "fun _ -> true"
let rec f : ∀%s[2 %s <= 1]. Box %s → Bool = fun x -> need x
|} name name name name name name in
        Checker.check_program (annotated (source "n"));
        refutes (source "x") ["requirement of need"] ());
    "a fractional equation cannot eliminate an integer existential" >:: (fun () ->
        let goal var =
          let v = NumDefs.Lin (2, 1, var) in
          let e = NumDefs.Eq (v, NumDefs.Cst (1, 1), dummy_loc) in
          let ctx = {Checker.item = "a fractional witness"; arm = None} in
          ["witness", Checker.ex [var] (Checker.leaves ctx "the witness equation" [a_num e])] in
        Checker.check_items (goal (VNam (Num_sort, "x")));
        match Checker.check_items (goal (VNam (Int_sort, "n"))) with
        | () -> assert_failure "the checker accepted a fractional integer witness"
        | exception Checker.Rejected {refuted; msg; _} ->
          assert_bool msg (refuted && contains msg "the witness equation"));
    "an integral constructor result can inhabit a rational slot" >:: (fun () ->
        let source = {|
datatype Box : num
datacons Whole : ∀n. Integer n ⟶ Box n
datacons Half : Box (1/2)
let rec f : ∀x. Box x → Bool = function Whole _ -> True | Half -> False
|} in
        Checker.check_program (annotated source);
        assert_equal None (verdict source));
    "branch order preserves a fractional alternative" >:: (fun () ->
        let source = {|
datatype Coordinate : num
datacons Whole : Coordinate 0
datacons Half : Coordinate (1/2)
let rising = efunction True -> Whole | False -> Half
let falling = efunction True -> Half | False -> Whole
|} in
        assert_equal None (verdict source));
    "grouped rejection prints the verdict on its first line" >:: (fun () ->
        let undecided = "undecided obligation", dummy_loc, false in
        let refuted = "refuted obligation", dummy_loc, true in
        let first_line failures =
          match Checker.report failures with
          | () -> assert_failure "the checker accepted the obligations"
          | exception Checker.Rejected {msg; _} ->
            List.hd (String.split_on_char '\n' msg) in
        assert_equal ~printer:Fun.id "Checker: [undecided] 2 obligations fail:"
          (first_line [undecided; undecided]);
        assert_equal ~printer:Fun.id "Checker: [refuted] 2 obligations fail:"
          (first_line [undecided; refuted]));
    (* The written schemes keep the checker's coverage of requirements
       that inference now refuses or adds to the inferred precondition. *)
    "#6: inference refuses the reachable erased arm of a guarded match" >::
      (* The refused residual keeps the arm, which then fails to type. *)
      refused InvarGenTTest.Type_mismatch erased_guard;
    "#6: the checker refutes a written erased arm of a guarded match" >::
      refutes erased_guard_written
        ["the branch ending in assert false is reachable"; "requirement of need"];
    (* The widened arm of real code is now reachable, and it is never
       excluded: the original programs fail on its type. *)
    "#6: the widened band of state_dependent_interval" >::
      refused InvarGenTTest.Type_mismatch
        (replace_once (InvarGenTTest.real_code_original "state_dependent_interval")
           ~sub:"2 <= r && r <= 4" ~by:"2 <= r && r <= 5");
    "#6: the widened band of four_state_interval" >::
      refused InvarGenTTest.Type_mismatch
        (replace_once (InvarGenTTest.real_code_original "four_state_interval")
           ~sub:"r <= 12" ~by:"r <= 13");
    "#93: a later caller must meet the projected minimum requirement" >::
      refused InvarGenTTest.Num_abduction dropped_extremum;
    "#7: the checker refutes a written min requirement" >::
      refutes extremum_written ["requirement of need"];
    "#76: inference refuses a min requirement on a pattern-bound index" >::
      refused InvarGenTTest.Hidden_extremum dropped_pattern_extremum;
    "#76: the checker refutes a written min requirement on a pattern-bound index" >::
      refutes pattern_extremum_written ["requirement of need"];
    "#93: replay must establish the projected maximum at a test in the same item" >::
      refused InvarGenTTest.Hidden_extremum dropped_max;
    "#7: the checker refutes a written max requirement" >::
      refutes max_written ["requirement of use"];
    "#93: the checker proves both exported preconditions" >:: (fun () ->
        List.iter (fun name ->
            match verdict (fixture_source name) with
            | None -> ()
            | Some (_, msg) -> assert_failure msg)
          ["exported_min_precondition"; "exported_max_precondition"]);
    "#7: inference refuses a written postcondition the body does not meet" >::
      refused ~iterations:4 InvarGenTTest.Hidden_extremum written_postcondition;
    "#7: the checker refutes the written postcondition at the arm" >::
      refutes ~normalize:true (replace_once written_postcondition
                                 ~sub:"let run" ~by:"let rec run")
        ["line 8, column 9"; "requirement of Ex"];
    "#7: inference refuses a guard opening a false postcondition" >::
      (* The refused residual keeps the arm, which then fails to type. *)
      refused ~iterations:4 InvarGenTTest.Type_mismatch postcondition_guard;
    "a toplevel pattern cannot export the hidden type it opens" >:: (fun () ->
        match Checker.check_program (escaped_hidden_type ()) with
        | () -> assert_failure "the checker accepted y : ∀a. a"
        | exception Checker.Rejected {msg; refuted; _} ->
          assert_bool ("the checker could not decide:\n" ^ msg) refuted;
          assert_bool msg (contains msg "in the type of y"));
    "#40: a toplevel pattern packs the hidden type it opens" >:: (fun () ->
        match verdict escaping_hidden_type with
        | None -> ()
        | Some (_, msg) -> assert_failure msg);
    "#40: a packed hidden order index keeps its sort" >:: (fun () ->
        match verdict hidden_order_index with
        | None -> ()
        | Some (_, msg) -> assert_failure msg);
    "#80: an order-indexed efunction result keeps its sort and passes the checker" >:: (fun () ->
        let source = {|
datatype Order : order
datatype Choice
datacons Left : ∀o. Order o ⟶ Choice
datacons Right : ∀o. Order o ⟶ Choice
let pick = efunction
  | Left x -> x
  | Right y -> y
|} in
        match verdict source with
        | None -> ()
        | Some (_, msg) -> assert_failure msg);
    "a type index chosen before a later universal is rejected" >:: (fun () ->
        match annotated_verdict quantifier_order with
        | None -> assert_failure "the checker accepted the early choice"
        | Some (_, msg) -> assert_bool msg (contains msg "line 7"));
    "the same index chosen after the universal is accepted" >::
      accepts_annotated quantifier_order_ok;
    "#37: append relies on the invariant of List" >::
      accepts_annotated invariant_append;
    "#37: unpack relies on the invariant Cargo takes from Packet" >::
      accepts_annotated invariant_cargo;
    "#37: a later constructor that breaks the invariant removes it" >::
      refutes_annotated (invariant_cargo ^ "datacons Owed : Cargo (-1)\n")
        "requirement of consume";
    "#37: a tower of successors has no invariant" >::
      refutes_annotated invariant_tower "requirement of nonnegative";
    "#37: a datatype without constructors has no invariant" >::
      refutes_annotated invariant_phantom "requirement of need";
    "#37: a function domain gives no invariant" >::
      refutes_annotated invariant_domain "requirement of need";
    "#37: derive_invariants skips Integer even with a declared constructor" >:: (fun () ->
      refutes_annotated invariant_literal "assert false is reachable" ();
      (* A literal need not satisfy NZero's index, even if a malformed
         program supplies both declarations to the invariant pass. *)
      let malformed = [
        ITypConstr (None, integertype, [Int_sort], None, dummy_loc);
        IValConstr (None, CNam "NZero", [], [], [], integertype,
                    [Alien (Num_term (NumDefs.Cst (0, 1)))], Written, dummy_loc);
      ] in
      assert_equal [] (Checker.derive_invariants malformed));
    "#37: a recursive value cannot use its own invariant" >::
      refutes_annotated invariant_knot "requirement of K";
    "#815 match-knot: a match cannot assume the recursive value's invariant" >::
      refutes_annotated match_knot "requirement of K";
    "#815 inner-guard: the outer pattern excludes the assertion" >::
      accepts_annotated (guarded_cascade 1);
    "#815 live-guard: the inner comparison admits zero" >::
      refutes_annotated (guarded_cascade 0) "the branch ending in assert false is reachable";
    "#80: a local let rec whose type mentions a witness cannot assume datatype invariants" >:: (fun () ->
        let decls = annotated {|
datatype Packet : int
datacons Pack : ∀n[0≤n]. Integer n ⟶ Packet n
external need : ∀n[0≤n]. Packet n → Bool = "fun _ -> true"
|} in
        let packet v = TCons (CNam "Packet", [TVar v]) in
        let bool_typ = TCons (booltype, []) in
        let k = num_v "k" and n = num_v "n" in
        let wrap body =
          mk_outer_letrec ~decls ~prov:Inferred "bad" ([], [], bool_typ) body in
        let assert_refutes label body =
          match Checker.check_program (wrap body) with
          | () -> assert_failure ("the checker accepted " ^ label)
          | exception Checker.Rejected {refuted = false; msg; _} ->
            assert_failure (label ^ " was undecided:\n" ^ msg)
          | exception Checker.Rejected {refuted = true; msg; _} ->
            assert_bool (label ^ ": " ^ msg)
              (contains msg "assert false is reachable") in
        let bad_fun = Lam (None, [One dummy_loc, [], AssertFalse dummy_loc], dummy_loc) in
        let ok_true = Cons (CNam "True", [], dummy_loc) in
        (* Direct witness: [k] is free in [h]'s scheme, so z3 must not be
           allowed to choose [k = -1] and falsify Packet's invariant [0 <= k]. *)
        let direct =
          mk_inferred_letrec "h" ([], [], Fun (packet k, bool_typ)) bad_fun ok_true in
        assert_refutes "a local let rec with a free witness" direct;
        (* Inherited witness: the outer [let rec] introduces witness [k];
           the inner [let rec] reuses [k] from scope without introducing new
           witnesses of its own, so [st.witnessed] must still block the invariant. *)
        let id_fun = Lam (None, [PVar ("x", dummy_loc), [], Var ("x", dummy_loc)], dummy_loc) in
        let nested =
          mk_inferred_letrec "f" ([], [], Fun (packet k, packet k)) id_fun
            (mk_inferred_letrec "g" ([], [], Fun (packet k, bool_typ)) bad_fun ok_true) in
        assert_refutes "a nested local let rec reusing an enclosing witness" nested;
        (* Positive control: even under an enclosing witness [k], a nested
           [let rec] whose universally quantified type [Packet n] does not
           mention [k] still receives Packet's invariant. *)
        let use_need =
          Lam (None,
               [PVar ("x", dummy_loc), [],
                App (Var ("need", dummy_loc), Var ("x", dummy_loc), dummy_loc)],
               dummy_loc) in
        let quantified =
          mk_inferred_letrec "f" ([], [], Fun (packet k, packet k)) id_fun
            (mk_inferred_letrec "ok" ([n], [], Fun (packet n, bool_typ)) use_need ok_true) in
        match Checker.check_program (wrap quantified) with
        | () -> ()
        | exception Checker.Rejected {msg; _} -> assert_failure msg);
    (* The written local scheme goes to the checker as it stands, without
       inference; the checker regenerates the body's obligations from it. *)
    "#248: a local let rec's body is checked against its written scheme" >:: (fun () ->
        let program local body = Printf.sprintf {|
let rec f : ∀n. Integer n → Integer (n + 1) = fun x ->
  let rec g : %s = fun y -> %s in
  g x
|} local body in
        let verdict local body = annotated_verdict (program local body) in
        let accepts what local body = match verdict local body with
          | None -> ()
          | Some (_, msg) -> assert_failure (what ^ ": " ^ msg) in
        let refutes what local body = match verdict local body with
          | None -> assert_failure ("the checker accepted " ^ what)
          | Some (false, msg) -> assert_failure (what ^ " was undecided:\n" ^ msg)
          | Some (true, msg) ->
            assert_bool (what ^ ": " ^ msg) (contains msg "does not follow") in
        accepts "a quantified scheme" "∀k. Integer k → Integer (k + 1)" "y + 1";
        refutes "a quantified scheme the body breaks" "∀k. Integer k → Integer (k + 1)" "y";
        accepts "a scheme over the enclosing n" "Integer n → Integer (n + 1)" "y + 1";
        refutes "a scheme over n the body breaks" "Integer n → Integer (n + 1)" "y + 2");
    "a variable binding cannot publish a scheme its definition lacks" >:: (fun () ->
        (* The right-hand side is checked as String; the published scheme
           of the bound variable must follow from it. *)
        let a = VNam (Type_sort, "a") in
        let binding published =
          ILetVal (None, PVar ("s", dummy_loc), String ("ok", dummy_loc),
                   ([], [], ty_string), ["s", published], no_choices, Inferred, dummy_loc) in
        let verdict published =
          try Checker.check_program [binding published]; None
          with Checker.Rejected {msg; _} -> Some msg in
        assert_equal None (verdict ([], [], ty_string));
        match verdict ([a], [], TVar a) with
        | None -> assert_failure "the checker accepted String as ∀a. a"
        | Some msg -> assert_bool msg (contains msg "the type of s"));
    "#754: an undecided simplification leaves the original signature" >:: (fun () ->
        let source = {|
external let mk : ∀n,k. Integer n → Integer k → ∃i[i≤max(n,k)].Integer i = "max"
let same x = mk x (x + 1)
|} in
        let run () =
          let _, annot = InvarGenTTest.infer_source ~check:true source in
          Format.asprintf "%a" pr_signature [List.hd (List.rev annot)] in
        assert_equal ~cmp:InvarGenTTest.equal_signature_tokens ~printer:Fun.id
          "val same : ∀n. Integer n → ∃k[k ≤ n + 1].Integer k" (run ());
        with_mock_solver ~plain:("unknown", "(:reason-unknown \"timeout\")") @@ fun script ->
        let saved = !Checker.solver_command in
        Fun.protect ~finally:(fun () -> Checker.solver_command := saved) @@ fun () ->
        Checker.solver_command := script;
        assert_equal ~cmp:InvarGenTTest.equal_signature_tokens ~printer:Fun.id
          "val same : ∀n. Integer n → ∃i[min (i, i + -1)≤n].Integer i" (run ()));
    "#754: the exported package guard must hold in both directions" >:: (fun () ->
        let items = infer_example "liquid_bsearch2_harder4" in
        Checker.check_program items;
        let change transform choices =
          match choices.views with
          | ["bsearch", [instance, ([i], guard, payload)]] ->
            let views = ["bsearch", [instance, ([i], transform i guard, payload)]] in
            {choices with views}
          | _ -> assert_failure "missing binary search view" in
        let refuses reason transform =
          let altered = List.map (function
              | ILetVal (d,p,e,s,b,c,prov,lc) ->
                ILetVal (d,p,e,s,b,change transform c,prov,lc)
              | ILetRecVal (d,x,e,s,t,c,prov,lc) ->
                ILetRecVal (d,x,e,s,t,change transform c,prov,lc)
              | item -> item) items in
          match Checker.check_program altered with
          | () -> assert_failure ("accepted a bad " ^ reason)
          | exception Checker.Rejected {refuted; msg; _} ->
            assert_bool msg (refuted && contains msg reason) in
        let force_zero v guard =
          A (Num_atom (NumDefs.Eq (Lin (1,1,v), Cst (0,1), dummy_loc))) :: guard in
        refuses "exported package guard" force_zero;
        refuses "original package guard" (fun _ _ -> []);
        refuses "malformed" (fun _ -> force_zero (VNam (Int_sort, "n99"))));
    "a right witness leaves no quantifier" >:: (fun () ->
        let items = with_use "q" abs_witness abs_refs (annotated hidden_index) in
        match counted items with
        | None, quantified -> assert_equal ~printer:string_of_int 0 quantified
        | Some (_, msg), _ -> assert_failure msg);
    "without a witness the quantifier stays" >:: (fun () ->
        match counted (annotated hidden_index) with
        | None, quantified -> assert_bool "no quantified query" (quantified > 0)
        | Some (_, msg), _ -> assert_failure msg);
    "a wrong witness is refuted" >:: (fun () ->
        (* [m = n] fails at negative [n]. *)
        let wrong = [{wvar = num_v "m"; wdef = WEq (TVar (num_v "u"))}] in
        refuted_by_witness "m = n"
          (with_use "q" wrong abs_refs (annotated hidden_index)));
    "#1204: an alias passes its source's private indices as witnesses" >:: (fun () ->
        (* Without the witnesses z3 does not decide these eight indices. An index
           that the source does not list after ∀ needs one too. *)
        List.iter (fun listed ->
            let items = infer_source ({|
datatype Cell : int
external let source : ∀|} ^ listed ^ {|[2 i ≤ n ∧ n ≤ 2 i + 1 ∧ 2 j ≤ i ∧
  i ≤ 2 j + 1 ∧ 2 k ≤ j ∧ j ≤ 2 k + 1 ∧ 3 l ≤ k + i ∧ k + i ≤ 3 l + 2 ∧ 3 m ≤ l + j ∧
  l + j ≤ 3 m + 1 ∧ 5 i1 ≤ m + n ∧ m + n ≤ 5 i1 + 3 ∧ 2 j1 ≤ i1 + i ∧ i1 + i ≤ 2 j1 + 1 ∧
  3 k1 ≤ j1 + n ∧ j1 + n ≤ 3 k1 + 1 ∧ 0 ≤ n]. Cell n = "source"
let alias = source
|}) in
            (match counted items with
             | None, quantified -> assert_equal ~printer:string_of_int 0 quantified
             | Some (_, msg), _ -> assert_failure msg);
            (* Each index in turn stands for [n]. *)
            let indices = List.concat_map (function
                | ILetVal (_, _, _, _, _, {uses = [_, (ws, _)]; _}, _, _) ->
                  List.map (fun w -> w.wvar) ws
                | _ -> []) items in
            assert_equal ~printer:string_of_int 8 (List.length indices);
            List.iter (fun wrong ->
                refuted_by_witness (var_str wrong ^ " = n") (List.map (function
                    | ILetVal (d, p, e, sch, b, ch, prov, lc) ->
                      let n = VNam (Int_sort, "n") in
                      let uses = List.map (fun (key, (ws, refs)) ->
                          key, (ws, List.map2 (fun w (ph, r) ->
                              ph, if w.wvar = wrong then WScope n else r) ws refs)) ch.uses in
                      ILetVal (d, p, e, sch, b, {ch with uses}, prov, lc)
                    | item -> item) items)) indices)
          ["n, i, j, k, l, m, i1, j1, k1"; "n, i"]);
    "a witness out of scope is rejected" >:: (fun () ->
        let refs = [num_v "u", WScope (num_v "zz")] in
        match counted (with_use "q" abs_witness refs (annotated hidden_index)) with
        | None, _ -> assert_failure "the checker accepted an unresolved witness"
        | Some (_, msg), _ -> assert_bool msg (contains msg "malformed"));
    "a witness for a parameter of the type is rejected" >:: (fun () ->
        let ws = [{wvar = num_v "n"; wdef = WEq (TVar (num_v "u"))}] in
        let refs = [num_v "u", WScheme (num_v "m")] in
        match counted (with_use "q" ws refs (annotated hidden_index)) with
        | None, _ -> assert_failure "the checker accepted a witness for n"
        | Some (_, msg), _ -> assert_bool msg (contains msg "malformed"));
    "an unsatisfiable scheme is refuted without a quantifier" >:: (fun () ->
        let items = annotated {|
datatype P : int
datacons Mk : ∀n. P n
let rec r : ∀n[n ≤ 0 ∧ 1 ≤ n]. P n = Mk
|} in
        match counted items with
        | None, _ -> assert_failure "the checker accepted an empty scheme"
        | Some (refuted, msg), quantified ->
          assert_bool msg (refuted && contains msg "satisfiability of the type");
          assert_equal ~printer:string_of_int 0 quantified);
    "a wrong fold coordinate of a cyclic value is refuted" >:: (fun () ->
        (* The exported [v = |u|] becomes [v = u]. *)
        let changed = ref false in
        let items = List.map (function
            | ILetRecVal (d, x, e, sch, tests, ch, prov, lc) when ch.uses <> [] ->
              let uses = List.map (fun (key, (ws, refs)) ->
                  key, (List.map (fun w -> match w.wdef with
                      | WAbs u when not !changed ->
                        changed := true; {w with wdef = WEq (num u)}
                      | _ -> w) ws, refs)) ch.uses in
              ILetRecVal (d, x, e, sch, tests, {ch with uses}, prov, lc)
            | item -> item) (infer_example "folded_cyclic_value") in
        assert_bool "no fold coordinate was exported" !changed;
        refuted_by_witness "a wrong fold coordinate" items);
    "a quadratic fold checks quantifier-free and refutes a wrong coordinate" >:: (fun () ->
        let items = infer_example "folded_quadratic_cycle" in
        (match counted items with
         | None, quantified -> assert_equal ~printer:string_of_int 0 quantified
         | Some (_, msg), _ -> assert_failure msg);
        let changed = ref false in
        let broken = List.map (function
            | ILetRecVal (d, x, e, sch, tests, ch, prov, lc) when ch.uses <> [] ->
              let uses = List.map (fun (key, (ws, refs)) ->
                  key, (List.map (fun w -> match w.wdef with
                      | WAbs u when not !changed ->
                        changed := true; {w with wdef = WEq (num u)}
                      | _ -> w) ws, refs)) ch.uses in
              ILetRecVal (d, x, e, sch, tests, {ch with uses}, prov, lc)
            | item -> item) items in
        assert_bool "no quadratic fold coordinate was exported" !changed;
        refuted_by_witness "a wrong quadratic fold coordinate" broken);
    "a wrong package parameter is refuted" >:: (fun () ->
        let changed = ref false in
        let items = List.map (function
            | ILetRecVal (d, x, e, sch, tests, ch, prov, lc) when ch.packages <> [] ->
              changed := true;
              let packages = List.map (function
                  | p, (WParams params, refs) ->
                    p, (WParams (List.map (fun t ->
                        if typ_is_numeric t then num (NumDefs.Cst (1000, 1)) else t)
                        params), refs)
                  | entry -> entry) ch.packages in
              ILetRecVal (d, x, e, sch, tests, {ch with packages}, prov, lc)
            | item -> item) (infer_example "liquid_heapsort_heapify_simpler2") in
        assert_bool "no package parameters were exported" !changed;
        match counted items with
        | None, _ -> assert_failure "the checker accepted wrong package parameters"
        | Some (refuted, msg), _ -> assert_bool msg refuted);
    "packages opened inside a local let rec body check quantifier-free" >:: (fun () ->
        let nested_source = {|
let f n =
  let rec loop i =
    if 0 <= i then
      let j = eif i <= n then i else n in
      let k = eif j <= n - 1 then j else n - 1 in
      loop (k - 1)
    else () in
  loop n
|} in
        let elim_source = {|
let f n =
  let rec loop x y =
    assert type x = y;
    if 0 <= x then
      let j = eif x <= n then x else n in
      loop (j - 1) (j - 1)
    else () in
  loop n n
|} in
        let nested_items = infer_source nested_source in
        (match counted nested_items with
         | None, quantified -> assert_equal ~printer:string_of_int 0 quantified
         | Some (_, msg), _ -> assert_failure msg);
        let elim_items = infer_source elim_source in
        (match counted elim_items with
         | None, quantified -> assert_equal ~printer:string_of_int 0 quantified
         | Some (_, msg), _ -> assert_failure msg);
        (* Corrupting an exported witness inside the local [let rec] is refuted. *)
        let changed = ref false in
        let broken = List.map (function
            | ILetVal (d, p, e, sch, schs, ch, prov, lc) when ch.packages <> [] ->
              changed := true;
              let packages = List.map (function
                  | pat, (WParams params, refs) ->
                    pat, (WParams (List.map (fun t ->
                        if typ_is_numeric t then num (NumDefs.Cst (1000, 1)) else t)
                        params), refs)
                  | entry -> entry) ch.packages in
              ILetVal (d, p, e, sch, schs, {ch with packages}, prov, lc)
            | item -> item) nested_items in
        assert_bool "no package witnesses were exported inside local let rec" !changed;
        match counted broken with
        | None, _ -> assert_failure "the checker accepted wrong local package parameters"
        | Some (refuted, msg), _ -> assert_bool msg refuted);
    "quantified premise encoding exposes package index equalities and opposite guard bounds" >:: (fun () ->
        let k = num_v "k" and w = num_v "w" in
        let i = num_v "i" and j = num_v "j" in
        let package tag args = TCons (Extype tag, args) in
        let eq a b = Eqty (a, b, dummy_loc) in
        let left = package 1 [TVar k; TVar w] in
        let right = package 1 [TVar i; TVar j] in
        let a = NumDefs.Lin (1, 1, k) and b = NumDefs.Lin (1, 1, j) in
        let leq a b = A (Num_atom (NumDefs.Leq (a, b, dummy_loc))) in
        let one_way = leq b (NumDefs.Cst (1, 1)) in
        let premises = [eq left right; leq a b; leq b a; one_way; leq a b] in
        let body = Checker.All ([k; w], Checker.Imp (premises, Checker.Conj [])) in
        let indices = Smt.formula
            [eq (TVar k) (TVar i); eq (TVar w) (TVar j);
             A (Num_atom (NumDefs.Eq (a, b, dummy_loc))); one_way] in
        assert_equal ~printer:Fun.id
          (Smt.forall [k; w] ("(=> " ^ indices ^ " true)"))
          (Checker.smt_query body);
        let other_tag = eq left (package 2 [TVar i; TVar j]) in
        assert_equal [other_tag] (Checker.index_equalities other_tag));
    "the recursive opening needs its conditional key" >:: (fun () ->
        let removed = ref false in
        let items = infer_example ~num_abduction_timeout:40 "limit_result_keys" in
        let body_only strip = List.map (function
            | ILetRecVal (d, x, e, sch, _, ch, prov, lc) ->
              let packages = if not strip then ch.packages else
                  List.filter (function
                      | PVar ("prior",_), (WIfLt _,_) -> removed := true; false
                      | _ -> true) ch.packages in
              ILetRecVal (d, x, e, sch, [], {ch with packages}, prov, lc)
            | item -> item) items in
        (match counted (body_only false) with
         | None, n -> assert_equal ~printer:string_of_int 0 n
         | Some (_, msg), _ -> assert_failure msg);
        let _, n = counted (body_only true) in
        assert_bool "no conditional key was exported at prior" !removed;
        assert_bool "removing the recursive key left no quantified query" (n>0));
    "a hand-written conditional key is checked at the strict boundary" >:: (fun () ->
        let open NumDefs in
        let i = num_v "i" and k = num_v "x" in
        let one = Cst (1,1) and key = Lin (1,1,k) in
        let no = Add [Cst (1,2); Lin (-1,2,i)] in
        let yes = Add [no; Lin (1,2,k)] in
        let refs = [i,WScope i; k,WScope k] in
        let base_source = fixture_source "limit_result_keys" in
        let run witness = counted (with_prior_key base_source (fun _ -> witness,refs)) in
        (match run (WIfLt (key,one,yes,no)) with
         | None, n -> assert_equal ~printer:string_of_int 0 n
         | Some (_,msg), _ -> assert_failure msg);
        let refutes reason = function
          | Some (true,msg), n ->
            assert_bool msg (contains msg reason);
            assert_equal ~printer:string_of_int 0 n
          | Some (false,msg), _ -> assert_failure msg
          | None, _ -> assert_failure ("accepted a key that fails " ^ reason) in
        refutes "assert false" (run (WParams [num yes]));
        refutes "requirement of Ex" (run (WParams [num (Cst (2,1))]));
        refutes "assert false" (run (WIfLt (one,key,no,yes)));
        let own = num_v "own" in
        refutes "witness for the package is malformed"
          (counted (with_prior_key base_source (fun p ->
               WIfLt (Lin (1,1,own),one,yes,no),
               (own,WOpened (p,"prior",[0])) :: refs))));
    "review 43 guarded non-inductive packages are refuted by the checker (#698)" >:: (fun () ->
        let open NumDefs in
        let i = num_v "i" and k = num_v "x" in
        let one = Cst (1,1) and key = Lin (1,1,k) in
        let no = Add [Cst (1,2); Lin (-1,2,i)] in
        let yes = Add [no; Lin (1,2,k)] in
        let refs = [i,WScope i; k,WScope k] in
        let cond_key = WIfLt (key,one,yes,no), refs in
        let captured_key = WParams [num (Lin (1,1,i)); num key], refs in
        let tri_key = WParams [num (Add [Cst (1,1); Lin (-1,1,i)])], [i,WScope i] in
        let single_key = WParams [num (Lin (1,1,i))], [i,WScope i] in
        let base_c = fixture_source "limit_result_keys" in
        let TestFixtures.Review43.{b = pkg_b; b_const_succ; b_captured; neg1 = pkg_b_neg1;
                                   stage1 = pkg_stage1; shifted = u_shift;
                                   min_tri_c; min_tri_b; min_single_c; min_single_b} =
          TestFixtures.Review43.variants ~minimal:base_c base_c in
        let saved_timeout = !Checker.timeout_ms and saved_rlimit = !Checker.rlimit in
        Fun.protect
          ~finally:(fun () ->
              Checker.timeout_ms := saved_timeout;
              Checker.rlimit := saved_rlimit)
          (fun () ->
              Checker.timeout_ms := 0;
              Checker.rlimit := 1_000_000;
              let accepts label source witness =
                match counted_placed (with_prior_key source (fun _ -> witness)) with
                | None, n -> assert_equal ~msg:label ~printer:string_of_int 0 n
                | Some (_, msg), _ -> assert_failure (label ^ " rejected: " ^ msg) in
              let refutes_successor ~bound label source witness =
                match counted_placed (with_prior_key source (fun _ -> witness)) with
                | Some (true, msg), n ->
                  assert_equal ~msg:label ~printer:string_of_int 0 n;
                  (* Distinguish the single failing successor package obligation
                     from guard reachability, malformed witnesses, and invalid keys. *)
                  assert_bool (label ^ " missing bound " ^ bound ^ ":\n" ^ msg)
                    (contains msg bound);
                  assert_bool (label ^ " message:\n" ^ msg)
                    (contains msg "does not follow (requirement of Ex");
                  assert_bool (label ^ " missing successor place:\n" ^ msg)
                    (contains msg "line 15, column 12" && contains msg "arm at line 14, column 4");
                  assert_bool (label ^ " had multiple failing obligations:\n" ^ msg)
                    (not (contains msg "obligations fail"));
                  assert_bool (label ^ " unexpectedly named assert false:\n" ^ msg)
                    (not (contains msg "assert false"));
                  assert_bool (label ^ " unexpectedly named requirement of run:\n" ^ msg)
                    (not (contains msg "requirement of run"));
                  assert_bool (label ^ " unexpectedly named malformed witness:\n" ^ msg)
                    (not (contains msg "malformed"))
                | Some (false, msg), _ ->
                  assert_failure (label ^ " undecided instead of refuted: " ^ msg)
                | None, _ ->
                  assert_failure (label ^ " unexpectedly accepted") in
              accepts "C_ind" base_c cond_key;
              accepts "B_ge0_const_succ" b_const_succ cond_key;
              accepts "B_ge0_captured" b_captured captured_key;
              accepts "min_tri_C" min_tri_c tri_key;
              accepts "min_single_C" min_single_c single_key;
              refutes_successor ~bound:"0 ≤ 2 l" "B_ge0" pkg_b cond_key;
              refutes_successor ~bound:"-1 ≤ 2 l" "B_ge_neg1" pkg_b_neg1 cond_key;
              refutes_successor ~bound:"-1 ≤ 2 l" "B_stage1" pkg_stage1 cond_key;
              refutes_successor ~bound:"+ 1 ≤ 1" "U_shift" u_shift cond_key;
              refutes_successor ~bound:"0 ≤ 2 l" "min_tri_B" min_tri_b tri_key;
              refutes_successor ~bound:"0 ≤ 2 l" "min_single_B" min_single_b single_key;
              (* Contrast: an invalid recursive key fails admission and the guard
                 alongside Ex1, rather than failing only the successor lower bound. *)
              (match counted_placed (with_prior_key base_c (fun _ -> WParams [num (Cst (2,1))], refs)) with
               | Some (true, msg), 0 ->
                 assert_bool msg (contains msg "obligations fail");
                 assert_bool msg (contains msg "requirement of run");
                 assert_bool msg (contains msg "assert false")
               | _ -> assert_failure "invalid key control did not produce multi-obligation refutation");
              (* Even without a supplied key witness, quantified checking still
                 refutes B on the same successor lower bound (since i=1, r=0
                 survives every admitted key). *)
              (match counted_placed (with_prior_key ~attach_key:false pkg_b (fun _ -> cond_key)) with
               | Some (true, msg), q ->
                 assert_bool "unguided check expected quantified queries" (q > 0);
                 assert_bool msg (contains msg "0 ≤ 2 l");
                 assert_bool msg (contains msg "does not follow (requirement of Ex");
                 assert_bool msg (contains msg "line 15, column 12")
               | Some (false, msg), _ ->
                 assert_failure ("unguided B undecided: " ^ msg)
               | None, _ ->
                 assert_failure "unguided B unexpectedly accepted");
              (* Negative control: resource exhaustion leaves the check undecided,
                 so it cannot satisfy a definite refutation assertion. *)
              Checker.rlimit := 1;
              match counted_placed (with_prior_key pkg_b (fun _ -> cond_key)) with
              | Some (false, msg), _ ->
                assert_bool msg (contains msg "could not decide")
              | Some (true, msg), _ ->
                assert_failure ("rlimit=1 unexpectedly refuted: " ^ msg)
              | None, _ ->
                assert_failure "rlimit=1 unexpectedly accepted"));
    "a pattern binding with a contradictory scheme is rejected" >:: (fun () ->
        (* Under a false constraint the body's obligation is vacuous, so the
           scheme itself must be satisfiable. *)
        let binding = ILetVal (None, One dummy_loc, String ("ok", dummy_loc),
                               ([], [CFalse dummy_loc], TCons (numtype, [num (NumDefs.Cst (0, 1))])),
                               [], no_choices, Inferred, dummy_loc) in
        match Checker.check_program [binding] with
        | () -> assert_failure "the checker accepted a contradictory scheme"
        | exception Checker.Rejected {msg; _} ->
          assert_bool msg (contains msg "satisfiability of the type"));
    "checker stats record wall time on a rejected program" >:: (fun () ->
        let before = Checker.stats.Checker.time in
        let binding = ILetVal (None, One dummy_loc, String ("ok", dummy_loc),
                               ([], [CFalse dummy_loc], TCons (numtype, [num (NumDefs.Cst (0, 1))])),
                               [], no_choices, Inferred, dummy_loc) in
        match Checker.check_program [binding] with
        | () -> assert_failure "the checker accepted a contradictory scheme"
        | exception Checker.Rejected _ ->
          assert_bool "expected Checker.stats.time to advance on rejection"
            (Checker.stats.Checker.time > before));
    "a missing solver is an error naming -no_check" >:: (fun () ->
        let old = !Checker.solver_command in
        Checker.solver_command := "invargent-no-such-solver -in";
        Fun.protect ~finally:(fun () -> Checker.solver_command := old) (fun () ->
            try Checker.check_program (annotated quantifier_order);
              assert_failure "the checker ran without a solver"
            with Report_toplevel (msg, _) ->
              assert_bool msg (contains msg "-no_check")));
    "#82: a numeric failure behind a tuple pattern blames the numeric requirement" >:: (fun () ->
        let source = {|
external let need : ∀n[0 ≤ n]. Integer n → Bool = "fun _ -> true"
let rec f : ∀n, m. (Integer n, Integer m) → Bool = fun (x, _) -> need x
|} in
        match annotated_verdict source with
        | None -> assert_failure "the checker accepted the program"
        | Some (false, msg) -> assert_failure ("the checker could not decide:\n" ^ msg)
        | Some (true, msg) ->
          assert_bool msg (contains msg "requirement of need");
          assert_bool ("type equation blamed for a numeric failure:\n" ^ msg)
            (not (contains msg "does not follow (type)")));
    "#82: a genuine type mismatch beside a numeric requirement still blames the type" >:: (fun () ->
        let source = {|
external let need : ∀n[0 ≤ n]. Integer n → Bool = "fun _ -> true"
let rec f : ∀n. (Bool, Integer n) → Bool = fun (x, _) -> need x
|} in
        match annotated_verdict source with
        | None -> assert_failure "the checker accepted the program"
        | Some (false, msg) -> assert_failure ("the checker could not decide:\n" ^ msg)
        | Some (true, msg) ->
          assert_bool msg (contains msg "does not follow (type)");
          assert_bool ("numeric requirement blamed for a type mismatch:\n" ^ msg)
            (not (contains msg "requirement of need")));
    "#84: native indices exclude the guarded arm and nearby inputs reach it" >:: (fun () ->
        (* Populate the package openings that inference records for the three
           [let] bindings named [seed_value], [prior], and [p] in
           [examples/joint_native_guard.gadt] and [examples/lattice_guard.gadt],
           so the checker runs on the fixtures directly without running abduction. *)
        let with_fixture_openings items =
          let extypes = List.filter_map (function
              | IValConstr (_, Extype i, _, _, _, _, _, _, _) -> Some i
              | _ -> None) items in
          let seed_ex, run_ex = match extypes with
            | [s; r] -> s, r
            | _ -> assert_failure "expected two existential packages" in
          let rec collect acc = function
            | Letin (_, (PVar (x, _) as p), e1, e2, _) ->
              let acc = match x with
                | "seed_value" -> (p, Some seed_ex) :: acc
                | "prior" | "p" -> (p, Some run_ex) :: acc
                | _ -> acc in
              collect (collect acc e1) e2
            | Letin (_, _, e1, e2, _) | App (e1, e2, _) | NumAdd (e1, e2, _) ->
              collect (collect acc e1) e2
            | NumCoef (_, e, _) | RuntimeFailure (e, _) -> collect acc e
            | Cons (_, es, _) -> List.fold_left collect acc es
            | Lam (_, cls, _) | ExLam (_, cls, _) ->
              List.fold_left (fun acc (_, gs, e) ->
                  let acc = List.fold_left (fun acc (a, b) ->
                      collect (collect acc a) b) acc gs in
                  collect acc e) acc cls
            | AssertLeq (a, b, c, _) | AssertEqty (a, b, c, _) ->
              collect (collect (collect acc a) b) c
            | Letrec (_, _, _, e1, e2, _) -> collect (collect acc e1) e2
            | Var _ | Num _ | String _ | AssertFalse _ | Hole _ -> acc in
          List.map (function
              | ILetRecVal (d, x, e, sch, tests, ch, prov, lc) ->
                let opened = List.fold_left collect (collect [] e) tests in
                ILetRecVal (d, x, e, sch, tests, {ch with opened}, prov, lc)
              | item -> item) items in
        List.iter (fun (name, old_bound, new_bound) ->
            let source = fixture_source name in
            let check s =
              Checker.check_program (with_fixture_openings (annotated ~normalize:true s)) in
            check source;
            let change s = replace_once s ~sub:old_bound ~by:new_bound in
            let changed = change (change source) in
            match check changed with
            | () -> assert_failure (name ^ " accepted a reachable guard")
            | exception Checker.Rejected {refuted; msg; _} ->
              assert_bool msg (refuted && contains msg "assert false is reachable"))
          ["joint_native_guard", "5 + -2 i + -2 l", "4 + -2 i + -2 l";
           "lattice_guard", "11 + -5 i", "10 + -5 i"]);
    "#82: an already-spent diagnosis budget skips follow-up queries" >:: (fun () ->
        let source = {|
external let need : ∀n, m[0 ≤ n ∧ 0 ≤ m ∧ n ≤ m]. Integer n → Integer m → Bool = "fun _ _ -> true"
let rec f : ∀n, m. (Integer n, Integer m) → Bool = fun (x, y) -> need x y
let rec g : ∀n, m. (Integer n, Integer m) → Bool = fun (x, y) -> need x y
|} in
        let obs = Checker.obligations_of (Checker.generate (annotated source)) in
        let solver = Smt.start !Checker.solver_command
            ~rlimit:!Checker.rlimit ~timeout_ms:!Checker.timeout_ms in
        Fun.protect ~finally:(fun () -> Smt.close solver) (fun () ->
            Smt.declare solver (Smt.declare_types (Checker.collect_constructors obs));
            (* With an already-spent budget, each obligation runs only its
               own verdict query and no diagnosis sub-queries. *)
            let q0 = Checker.stats.Checker.queries in
            let failures =
              Checker.failures_of ~budget:{Checker.remaining_ms = Some 0.} solver obs in
            let q1 = Checker.stats.Checker.queries in
            assert_equal ~printer:string_of_int 2 (List.length failures);
            assert_equal ~printer:string_of_int (List.length obs) (q1 - q0);
            List.iter (fun (msg, _, refuted) ->
                assert_bool msg refuted;
                assert_bool msg (contains msg "diagnosis time limit reached");
                assert_bool ("fallback must not assert individual failures:\n" ^ msg)
                  (not (contains msg "does not follow")))
              failures;
            (* With a live budget, diagnosis runs sub-queries and charges time
               to the shared budget across the program. *)
            let budget = Checker.new_diag_budget !Checker.timeout_ms in
            let before = Option.get budget.Checker.remaining_ms in
            let q2 = Checker.stats.Checker.queries in
            let narrowed = Checker.failures_of ~budget solver obs in
            let q3 = Checker.stats.Checker.queries in
            assert_equal ~printer:string_of_int 2 (List.length narrowed);
            assert_bool "diagnosis ran sub-queries" (q3 - q2 > List.length obs);
            assert_bool "diagnosis charged elapsed time to budget"
              (Option.get budget.Checker.remaining_ms < before);
            List.iter (fun (msg, _, refuted) ->
                assert_bool msg refuted;
                assert_bool msg (contains msg "requirement of need");
                assert_bool msg (not (contains msg "does not follow (type)")))
              narrowed));
    "#139: zero timeout still diagnoses a failed requirement" >:: (fun () ->
        let source = {|
external let need : ∀n, m[0 ≤ n ∧ 0 ≤ m ∧ n ≤ m]. Integer n → Integer m → Bool = "fun _ _ -> true"
let rec f : ∀n, m. (Integer n, Integer m) → Bool = fun (x, y) -> need x y
|} in
        let old_timeout = !Checker.timeout_ms in
        Checker.timeout_ms := 0;
        let lines =
          Fun.protect ~finally:(fun () -> Checker.timeout_ms := old_timeout) @@ fun () ->
          solver_log_lines (fun () ->
              refutes_annotated source "does not follow (requirement of need)" ()) in
        (* Only the solver's timeout commands matter here. Ignore assertions
           and resource-limit settings. *)
        let timeouts =
          List.filter (String.starts_with ~prefix:"(set-option :timeout ") lines in
        assert_bool "the transcript must record a timeout setting" (timeouts <> []);
        List.iter (assert_equal ~printer:Fun.id "(set-option :timeout 0)") timeouts;
        assert_bool "a tactic must have no wall-clock cap"
          (not (List.exists (fun line ->
               String.starts_with ~prefix:"(check-sat-using " line && contains line "(try-for ")
               lines)));
    "required verdict diagnostics include the solver version and limits" >:: (fun () ->
        let items = annotated {|
external let need : ∀n, m[n ≤ m]. Integer n → Integer m → Bool = "fun _ _ -> true"
let rec f : ∀n, k, m[n ≤ k ∧ k ≤ m]. (Integer n, Integer k, Integer m) → Bool =
  fun (x, _, y) -> need x y
|} in
        Checker.check_program items;
        let saved = !Checker.rlimit in
        Checker.rlimit := 1;
        Fun.protect ~finally:(fun () -> Checker.rlimit := saved) @@ fun () ->
        match InvarGenTTest.run_required_verdict "<inline>" (fun () -> Checker.check_program items) with
        | () -> assert_failure "expected resource exhaustion at a limit of 1"
        | exception Checker.Rejected { refuted = false; msg; _ } ->
          assert_bool msg (contains msg "<inline> ran with z3 (:version \"");
          assert_bool msg (contains msg "base -check_rlimit 1 and -check_timeout 0");
          assert_bool msg (contains msg "[the solver ran out of its resource limit: canceled; see -check_rlimit]");
          assert_bool msg (not (contains msg "ambiguous"))
        | exception Checker.Rejected { refuted = true; msg; _ } ->
          assert_failure ("expected an undecided verdict, got:\n" ^ msg));
    "#82: Smt.check with an expired deadline returns timeout without invoking the solver" >:: (fun () ->
        let solver = Smt.start !Checker.solver_command
            ~rlimit:!Checker.rlimit ~timeout_ms:!Checker.timeout_ms in
        Fun.protect ~finally:(fun () -> Smt.close solver) (fun () ->
            let ans, lines = capture_solver_log (fun () ->
                Smt.push solver;
                Smt.assert_ solver "true";
                let ans = Smt.check ~deadline:(Unix.gettimeofday () -. 1.) solver in
                Smt.pop solver;
                ans) in
            assert_equal (Smt.Unknown (Smt.Single "timeout")) ans;
            let logged = String.concat "\n" lines in
            assert_bool ("solver was invoked:\n" ^ logged)
              (not (contains logged "check-sat"))));
    "#139: cvc5 stops at the diagnosis deadline and checks the next obligation" >:: (fun () ->
        if not (Smt.in_path "cvc5") then (
          skip_if (Sys.getenv_opt "INVARGENT_REQUIRE_CVC5" <> Some "1")
            "cvc5 is not on PATH";
          assert_failure "INVARGENT_REQUIRE_CVC5=1, but cvc5 is not on PATH");
        let solver = Smt.start "cvc5 --incremental" ~rlimit:0 ~timeout_ms:3000 in
        Fun.protect ~finally:(fun () -> Smt.close solver) @@ fun () ->
        Smt.assert_ solver "false";
        Smt.reset solver;
        Smt.declare solver "(declare-const a Int)";
        Smt.assert_ solver "(> a 1)";
        assert_equal Smt.Sat (Smt.check ~deadline:(Unix.gettimeofday () +. 2.) solver);
        Smt.push solver;
        Smt.declare solver "(declare-const b Int)";
        Smt.declare solver "(declare-const c Int)";
        Smt.assert_ solver
          "(and (> b 1) (> c 1) (= (+ (* a a a) (* b b b)) (* c c c)))";
        let (answer, elapsed), lines = capture_solver_log (fun () ->
            let start = Unix.gettimeofday () in
            let answer = Smt.check ~deadline:(start +. 0.1) solver in
            answer, Unix.gettimeofday () -. start) in
        assert_bool "the query must start before expiry" (List.mem "(check-sat)" lines);
        assert_equal (Smt.Unknown (Smt.Single "timeout")) answer;
        (* Allow for scheduling delays on a shared runner, well short of 3 s. *)
        assert_bool (Printf.sprintf "100 ms left, but cvc5 took %.3f s" elapsed)
          (elapsed >= 0.09 && elapsed < 1.);
        Smt.pop solver;
        Smt.push solver;
        Smt.assert_ solver "(= a 1)";
        assert_equal Smt.Unsat (Smt.check solver);
        Smt.pop solver;
        assert_equal Smt.Sat (Smt.check solver));
    "#139: cvc5 deadline covers a partial reason for unknown" >:: (fun () ->
        skip_if (not (Smt.in_path "python3")) "python3 is not on PATH";
        with_mock_solver ~name:"cvc5" ~plain:("unknown", "") ~stall_reason:true
          (fun script ->
             let solver = Smt.start script ~rlimit:0 ~timeout_ms:3000 in
             Fun.protect ~finally:(fun () -> Smt.close solver) @@ fun () ->
             let answer, lines = capture_solver_log (fun () ->
                 Smt.check ~deadline:(Unix.gettimeofday () +. 0.2) solver) in
             assert_bool "missing reason request" (List.mem "(get-info :reason-unknown)" lines);
             assert_equal (Smt.Unknown (Smt.Single "timeout")) answer));
    "#1311: a solver that is slow within its limits still answers" >:: (fun () ->
        InvarGenTTest.with_export_dir ~prefix:"invargent_slow_" (fun dir ->
            (* The solver takes longer than the grace period, but not longer
               than the limits it was given allow. *)
            let answers_late ?time_left name (rlimit, timeout_ms) =
              let script = Filename.concat dir name in
              InvarGenTTest.write_text_file script
                "#!/bin/sh\n\
                 while read -r line; do\n\
                   case \"$line\" in\n\
                     *ready*) echo ready ;;\n\
                     *check-sat*) sleep 1; echo unsat ;;\n\
                     *exit*) exit 0 ;;\n\
                   esac\n\
                 done\n";
              Unix.chmod script 0o700;
              let waits = { Smt.default_waits with grace = 0.5 } in
              let solver = Smt.start ~waits script ~rlimit ~timeout_ms in
              Fun.protect ~finally:(fun () -> Smt.close solver) (fun () ->
                  Smt.assert_ solver "false";
                  let deadline =
                    Option.map (fun s -> Unix.gettimeofday () +. s) time_left in
                  assert_equal ~msg:name Smt.Unsat (Smt.check ?deadline solver)) in
            List.iter (answers_late "z3") [1000, 10_000; 1_000_000, 0; 0, 0];
            (* Only z3 and cvc5 are given the resource limit. *)
            answers_late "solver.sh" (1, 0);
            (* Only z3 is told that a diagnosis query has less time. *)
            answers_late "solver.sh" ~time_left:0.1 (1000, 10_000)));
    "#1311: z3 takes the largest limits, and nothing larger" >:: (fun () ->
        let takes option value =
          let solver = Smt.start "z3 -in" ~rlimit:1000 ~timeout_ms:1000 in
          Fun.protect ~finally:(fun () -> Smt.close solver) (fun () ->
              Smt.send solver (Printf.sprintf "(set-option :%s %d)" option value);
              match Smt.confirm_running solver with
              | () -> true
              | exception Smt.Solver_failure _ -> false) in
        List.iter (fun (option, scale, most) ->
            assert_bool (option ^ " at its largest") (takes option (scale * most));
            assert_bool (option ^ " past its largest") (not (takes option (scale * (most + 1)))))
          ["timeout", 1, Smt.max_timeout_ms; "rlimit", Smt.qe_scale, Smt.max_rlimit]);
    "#784: checker composition keeps unaffected bindings" >:: (fun () ->
        let x = VId (Type_sort, 1) and y = VId (Type_sort, 2)
        and z = VId (Type_sort, 3) in
        let a = TCons (CNam "A", []) in
        let keep = Fun (a, a), dummy_loc in
        let sb = varmap_of_assoc [z, keep; y, (TVar x, dummy_loc)] in
        match Checker.bind_opt x a dummy_loc sb with
        | None -> assert_failure "unexpected overflow"
        | Some updated ->
          assert_bool "unaffected binding copied" (VarMap.find z updated == keep);
          assert_equal (a, dummy_loc) (VarMap.find y updated));

    "#136: deep dyadic substitution overflow hoists defining equations without quantifiers" >:: (fun () ->
        let ok_source = {|
datatype D : num
datacons Step : ∀x[0 ≤ x]. D (1099511627777/1099511627776 x) ⟶ D x
let rec loop : ∀x[1 ≤ x ∧ 1 ≤ 1099511627777/1099511627776 x]. D x = Step loop
let rec use : D 1 = loop
|} in
        let ok_verdict, ok_q = counted (annotated ok_source) in
        assert_equal ~printer:string_of_int 0 ok_q;
        (match ok_verdict with
         | None -> ()
         | Some (_, msg) -> assert_failure ("expected accepted:\n" ^ msg));
        (match verdict ok_source with
         | None -> ()
         | Some (_, msg) -> assert_failure ("expected inferred+checked accepted:\n" ^ msg));
        let witnessed_source = {|
datatype D : num
datacons Step : ∀x[0 ≤ x]. D (1099511627777/1099511627776 x) ⟶ D x
let rec loop : ∀x, y[1 ≤ x ∧ 1 ≤ y ∧ y ≤ 1099511627777/1099511627776 x]. D x = Step loop
let use : D 1 = loop
|} in
        (match verdict witnessed_source with
         | None -> ()
         | Some (_, msg) -> assert_failure ("expected witnessed accepted:\n" ^ msg));
        let bad_source = {|
datatype D : num
datacons Step : ∀x[0 ≤ x]. D (1099511627777/1099511627776 x) ⟶ D x
let rec loop : ∀x[0 ≤ x ∧ 1099511627777/1099511627776 x ≤ 1]. D x = Step loop
|} in
        let bad_verdict, bad_q = counted (annotated bad_source) in
        assert_equal ~printer:string_of_int 0 bad_q;
        match bad_verdict with
        | Some (true, msg) ->
          assert_bool ("expected requirement of loop in:\n" ^ msg)
            (contains msg "requirement of loop")
        | Some (false, msg) -> assert_failure ("expected refuted, got undecided:\n" ^ msg)
        | None -> assert_failure "expected refuted, got accepted");
    "#136: chained dyadic equations in one_point stay sound without int overflow" >:: (fun () ->
        let chain =
          "0 ≤ x0 ∧ 0 ≤ y0"
          ^ " ∧ x1 = 3/5 x0 + 4/5 y0"
          ^ " ∧ x2 = 15/17 x1 + 8/17 y1 ∧ 0 ≤ y1"
          ^ " ∧ x3 = 63/65 x2 + 16/65 y2 ∧ 0 ≤ y2"
          ^ " ∧ x4 = 255/257 x3 + 32/257 y3 ∧ 0 ≤ y3"
          ^ " ∧ x5 = 1023/1025 x4 + 64/1025 y4 ∧ 0 ≤ y4"
          ^ " ∧ x6 = 4095/4097 x5 + 128/4097 y5 ∧ 0 ≤ y5"
          ^ " ∧ x7 = 16383/16385 x6 + 256/16385 y6 ∧ 0 ≤ y6"
          ^ " ∧ x8 = 65535/65537 x7 + 512/65537 y7 ∧ 0 ≤ y7"
          ^ " ∧ x9 = 262143/262145 x8 + 1024/262145 y8 ∧ 0 ≤ y8"
          ^ " ∧ x10 = 1048575/1048577 x9 + 2048/1048577 y9 ∧ 0 ≤ y9"
          ^ " ∧ x11 = 4194303/4194305 x10 + 4096/4194305 y10 ∧ 0 ≤ y10"
          ^ " ∧ x12 = 16777215/16777217 x11 + 8192/16777217 y11 ∧ 0 ≤ y11"
          ^ " ∧ x13 = 67108863/67108865 x12 + 16384/67108865 y12 ∧ 0 ≤ y12"
          ^ " ∧ x14 = 268435455/268435457 x13 + 32768/268435457 y13 ∧ 0 ≤ y13" in
        let header =
          "datatype T : num\ndatacons Mk : ∀x. T x\n"
          ^ "let rec ok : ∀x, x0, y0, x1, y1, x2, y2, x3, y3, x4, y4, x5, y5, x6, y6, x7, y7, x8, y8, x9, y9, x10, y10, x11, y11, x12, y12, x13, y13, x14[" in
        let ok_source = header ^ chain ^ " ∧ x = x14]. T x = Mk\n" in
        let ok_verdict, ok_q = counted (annotated ok_source) in
        assert_equal ~printer:string_of_int 0 ok_q;
        (match ok_verdict with
         | None -> ()
         | Some (_, msg) -> assert_failure ("expected accepted:\n" ^ msg));
        let unsat_source = header ^ chain ^ " ∧ x14 ≤ -1 ∧ x = x14]. T x = Mk\n" in
        let bad_verdict, bad_q = counted (annotated unsat_source) in
        assert_equal ~printer:string_of_int 0 bad_q;
        match bad_verdict with
        | Some (true, msg) ->
          assert_bool ("expected satisfiability failure in:\n" ^ msg)
            (contains msg "satisfiability of the type of ok")
        | Some (false, msg) -> assert_failure ("expected refuted, got undecided:\n" ^ msg)
        | None -> assert_failure "expected refuted, got accepted");
    "#136: integer mode and int sort do not hoist non-integral equations under Ex" >:: (fun () ->
        let v = num_v "y" and x = num_v "x" in
        let vi = VNam (Int_sort, "i") and xi = VNam (Int_sort, "j") in
        let big = 1099511627777 and den = 1099511627776 in
        let ctx = {Checker.item = "test"; arm = None} in
        let leaf = Checker.mk_leaf ~ctx ~what:"test" in
        let eq = A (Num_atom (NumDefs.Eq (NumDefs.Lin (2, 1, v),
                                          NumDefs.Lin (big, den, x), dummy_loc))) in
        let bound = A (Num_atom (NumDefs.Leq (NumDefs.Lin (big, den, v),
                                              NumDefs.Cst (0, 1), dummy_loc))) in
        let formula = Checker.Ex ([v], Checker.Atoms [leaf eq; leaf bound]) in
        let int_eq = A (Num_atom (NumDefs.Eq (NumDefs.Lin (2, 1, vi),
                                              NumDefs.Lin (1, 1, xi), dummy_loc))) in
        let int_bound = A (Num_atom (NumDefs.Leq (NumDefs.Lin (1, 1, vi),
                                                  NumDefs.Cst (0, 1), dummy_loc))) in
        let int_formula = Checker.Ex ([vi], Checker.Atoms [leaf int_eq; leaf int_bound]) in
        let mixed_eq = A (Num_atom (NumDefs.Eq (NumDefs.Lin (1, 1, vi),
                                                NumDefs.Lin (1, 1, x), dummy_loc))) in
        let mixed_formula = Checker.Ex ([vi], Checker.Atoms [leaf mixed_eq; leaf int_bound]) in
        let saved = !Smt.int_mode in
        Fun.protect ~finally:(fun () -> Smt.int_mode := saved) (fun () ->
            Smt.int_mode := false;
            (match Checker.simplify formula with
             | Checker.All ([w], Checker.Imp (_, _)) when w = v -> ()
             | other ->
               assert_failure ("expected real-mode hoist to All, got: "
                               ^ Format.asprintf "%a" Checker.pr_f other));
            (match Checker.simplify int_formula with
             | Checker.Ex ([w], _) when w = vi -> ()
             | other ->
               assert_failure ("Int_sort variable must not hoist half-integer equation, got: "
                               ^ Format.asprintf "%a" Checker.pr_f other));
            (match Checker.simplify mixed_formula with
             | Checker.Ex ([w], _) when w = vi -> ()
             | other ->
               assert_failure ("Int_sort variable must not hoist rational equation, got: "
                               ^ Format.asprintf "%a" Checker.pr_f other));
            Smt.int_mode := true;
            match Checker.simplify formula with
            | Checker.Ex ([w], _) when w = v -> ()
            | other ->
              assert_failure ("integer mode must keep Ex for non-integral equation, got: "
                              ^ Format.asprintf "%a" Checker.pr_f other)));
    "#136: Horn premise elimination preserves overflowing numeric equations" >:: (fun () ->
        let k = num_v "x" and m = num_v "y" in
        let big = 1099511627777 and den = 1099511627776 in
        let ctx = {Checker.item = "test"; arm = None} in
        let leaf = Checker.mk_leaf ~ctx ~what:"test" in
        let eq = A (Num_atom (NumDefs.Eq (NumDefs.Lin (1, 1, k),
                                          NumDefs.Lin (big, den, m), dummy_loc))) in
        let goal = A (Num_atom (NumDefs.Leq (NumDefs.Lin (big, den, k),
                                             NumDefs.Cst (1, 1), dummy_loc))) in
        let f = Checker.All ([k], Checker.Imp ([eq], Checker.Atoms [leaf goal])) in
        (match Horn.eliminate_premises f with
         | Checker.All ([w], Checker.Imp (prem, Checker.Atoms _))
           when w = k && prem <> [] -> ()
         | other ->
           assert_failure ("expected Horn.eliminate_premises to preserve overflowing premise, got: "
                           ^ Format.asprintf "%a" Checker.pr_f other));
        let source = {|
datatype D : num
datacons Step : ∀x[0 ≤ x]. D (1099511627777/1099511627776 x) ⟶ D x
let rec loop : ∀x[1 ≤ x ∧ 1 ≤ 1099511627777/1099511627776 x]. D x = Step loop
let rec use : D 1 = loop
|} in
        let clauses, _, _ = Horn.clauses (annotated source) in
        assert_bool "expected Horn clauses" (clauses <> []);
        (* A hoisted defining equation that overflows when [Horn.clauses_of_obligation]
           solves it for another variable must be preserved in the premises rather
           than crashing in [Checker.subst_f]. *)
        let x = num_v "x" and y = num_v "y" and z = num_v "z" in
        let a = 1099511627776 in
        let eq = A (Num_atom (NumDefs.Eq (NumDefs.Lin (1, a, y),
                                          NumDefs.Add [NumDefs.Lin (1, 1, x);
                                                       NumDefs.Lin (a, 1, z)],
                                          dummy_loc))) in
        let leq = A (Num_atom (NumDefs.Leq (NumDefs.Lin (a, 1, x),
                                            NumDefs.Lin (1, 1, y),
                                            dummy_loc))) in
        let hoisted = Checker.simplify (Checker.Ex ([y], Checker.Atoms [leaf eq; leaf leq])) in
        let obs = Checker.split [x; z] [] [] hoisted in
        let hclauses = List.concat_map Horn.clauses_of_obligation obs in
        assert_bool "expected clauses from hoisted overflowing obligation" (hclauses <> []));
    "#136: review 61 n=12 written program gets a checker verdict instead of crashing" >:: (fun () ->
        let source = {|
datatype Probe : num * num * num
datacons Spin : ∀x,y,z[x≤1+z]. Probe (16777215/16777217 x + -8192/16777217 y,8192/16777217 x + 16777215/16777217 y,1099511627777/1099511627776 z) ⟶ Probe (x,y,z)
let rec probe : ∀x,y,z,x0,y0,x1,y1,x2,y2,x3,y3,x4,y4,x5,y5,x6,y6,x7,y7,x8,y8,x9,y9,x10,y10,x11,y11,x12,y12,x13,y13,x14,y14,x15,y15,x16,y16,x17,y17,x18,y18,x19,y19,x20,y20[16777215/16777217 x + -8192/16777217 y≤x0 ∧ -16777215/16777217 x + 8192/16777217 y≤x0 ∧ 8192/16777217 x + 16777215/16777217 y≤y0 ∧ -8192/16777217 x + -16777215/16777217 y≤y0 ∧ 1≤z ∧ x≤1+z ∧ x1=3/5 x0 + 4/5 y0 ∧ 3/5 y0 + -4/5 x0≤y1 ∧ 4/5 x0 + -3/5 y0≤y1 ∧ x2=15/17 x1 + 8/17 y1 ∧ 15/17 y1 + -8/17 x1≤y2 ∧ 8/17 x1 + -15/17 y1≤y2 ∧ x3=63/65 x2 + 16/65 y2 ∧ 63/65 y2 + -16/65 x2≤y3 ∧ 16/65 x2 + -63/65 y2≤y3 ∧ x4=255/257 x3 + 32/257 y3 ∧ 255/257 y3 + -32/257 x3≤y4 ∧ 32/257 x3 + -255/257 y3≤y4 ∧ x5=1023/1025 x4 + 64/1025 y4 ∧ 1023/1025 y4 + -64/1025 x4≤y5 ∧ 64/1025 x4 + -1023/1025 y4≤y5 ∧ x6=4095/4097 x5 + 128/4097 y5 ∧ 4095/4097 y5 + -128/4097 x5≤y6 ∧ 128/4097 x5 + -4095/4097 y5≤y6 ∧ x7=16383/16385 x6 + 256/16385 y6 ∧ 16383/16385 y6 + -256/16385 x6≤y7 ∧ 256/16385 x6 + -16383/16385 y6≤y7 ∧ x8=65535/65537 x7 + 512/65537 y7 ∧ 65535/65537 y7 + -512/65537 x7≤y8 ∧ 512/65537 x7 + -65535/65537 y7≤y8 ∧ x9=262143/262145 x8 + 1024/262145 y8 ∧ 262143/262145 y8 + -1024/262145 x8≤y9 ∧ 1024/262145 x8 + -262143/262145 y8≤y9 ∧ x10=1048575/1048577 x9 + 2048/1048577 y9 ∧ 1048575/1048577 y9 + -2048/1048577 x9≤y10 ∧ 2048/1048577 x9 + -1048575/1048577 y9≤y10 ∧ x11=4194303/4194305 x10 + 4096/4194305 y10 ∧ 4194303/4194305 y10 + -4096/4194305 x10≤y11 ∧ 4096/4194305 x10 + -4194303/4194305 y10≤y11 ∧ x12=16777215/16777217 x11 + 8192/16777217 y11 ∧ 16777215/16777217 y11 + -8192/16777217 x11≤y12 ∧ 8192/16777217 x11 + -16777215/16777217 y11≤y12 ∧ x13=67108863/67108865 x12 + 16384/67108865 y12 ∧ 67108863/67108865 y12 + -16384/67108865 x12≤y13 ∧ 16384/67108865 x12 + -67108863/67108865 y12≤y13 ∧ x14=268435455/268435457 x13 + 32768/268435457 y13 ∧ 268435455/268435457 y13 + -32768/268435457 x13≤y14 ∧ 32768/268435457 x13 + -268435455/268435457 y13≤y14 ∧ x15=1073741823/1073741825 x14 + 65536/1073741825 y14 ∧ 1073741823/1073741825 y14 + -65536/1073741825 x14≤y15 ∧ 65536/1073741825 x14 + -1073741823/1073741825 y14≤y15 ∧ x16=4294967295/4294967297 x15 + 131072/4294967297 y15 ∧ 4294967295/4294967297 y15 + -131072/4294967297 x15≤y16 ∧ 131072/4294967297 x15 + -4294967295/4294967297 y15≤y16 ∧ x17=17179869183/17179869185 x16 + 262144/17179869185 y16 ∧ 17179869183/17179869185 y16 + -262144/17179869185 x16≤y17 ∧ 262144/17179869185 x16 + -17179869183/17179869185 y16≤y17 ∧ x18=68719476735/68719476737 x17 + 524288/68719476737 y17 ∧ 68719476735/68719476737 y17 + -524288/68719476737 x17≤y18 ∧ 524288/68719476737 x17 + -68719476735/68719476737 y17≤y18 ∧ x19=274877906943/274877906945 x18 + 1048576/274877906945 y18 ∧ 274877906943/274877906945 y18 + -1048576/274877906945 x18≤y19 ∧ 1048576/274877906945 x18 + -274877906943/274877906945 y18≤y19 ∧ x20=1099511627775/1099511627777 x19 + 2097152/1099511627777 y19 ∧ 1099511627775/1099511627777 y19 + -2097152/1099511627777 x19≤y20 ∧ 2097152/1099511627777 x19 + -1099511627775/1099511627777 y19≤y20 ∧ y20≤2097152/1099511627775 x20 ∧ x20 + 1/1048576 y20≤1+1099511627777/1099511627776 z]. Probe (x,y,z) = Spin probe
let use : Probe (2,0,1) = probe
|} in
        Terms.reset_state ();
        Infer.reset_state ();
        let program = Parser.program Lexer.token (Lexing.from_string source) in
        let _, annot =
          InvarGenTTest.infer_program ~check:false program in
        let old_rlimit = !Checker.rlimit in
        Checker.rlimit := 10_000;
        let res, q =
          Fun.protect ~finally:(fun () -> Checker.rlimit := old_rlimit)
            (fun () -> counted annot) in
        assert_equal ~printer:string_of_int 0 q;
        match res with
        | Some (false, msg) ->
          assert_bool ("expected undecided verdict:\n" ^ msg)
            (contains msg "[undecided]")
        | None ->
          assert_failure "expected [undecided] under rlimit=10_000, got accepted"
        | Some (true, msg) ->
          assert_failure ("expected [undecided], got refuted:\n" ^ msg));
    "#24: inconclusive invariant derivation downgrades retry failure to undecided" >:: (fun () ->
        let n = VNam (Int_sort, "n") in
        let goal = Checker.Atoms [{
            atom = A (Num_atom (NumDefs.Leq (NumDefs.Cst (0, 1), NumDefs.Lin (1, 1, n), dummy_loc)));
            ctx = { item = "unpack"; arm = None };
            kind = Checker.Other;
            what = "requirement of consume";
          }] in
        let item = "unpack", Checker.All ([n], goal) in
        let retry _solver = ["unpack", Checker.All ([n], goal), false], false in
        (match Checker.check_items ~retry [item] with
         | () -> assert_failure "expected incomplete-invariant failure to reject"
         | exception Checker.Rejected { refuted = false; _ } -> ()
         | exception Checker.Rejected { refuted = true; msg; _ } ->
           assert_failure ("incomplete invariant derivation must not report refuted=true:\n" ^ msg));
        (* Also verify solve_invariants_status itself sets complete=false when
           the solver returns unknown (regression for right-to-left tuple eval). *)
        let script = Filename.temp_file "invargent_mock_smt_" ".sh" in
        let oc = open_out script in
        output_string oc
          "while IFS= read -r line; do\n\
           case \"$line\" in\n\
             '(echo \"ready\")') printf 'ready\\n' ;;\n\
             '(check-sat'*) printf 'unknown\\n' ;;\n\
             '(get-info :reason-unknown)') printf '(:reason-unknown \"timeout\")\\n' ;;\n\
             '(exit)') exit 0 ;;\n\
           esac\n\
           done\n";
        close_out oc;
        Fun.protect ~finally:(fun () -> if Sys.file_exists script then Sys.remove script)
          (fun () ->
             let solver = Smt.start ("/bin/sh " ^ script) ~rlimit:1000 ~timeout_ms:1000 in
             Fun.protect ~finally:(fun () -> Smt.close solver) (fun () ->
                 let src = {|
datatype Nat : int
datacons Z : Nat 0
datacons S : ∀n. Nat n ⟶ Nat (n + 1)
|} in
                 let invariants, complete =
                   Checker.derive_invariants_status ~solver (annotated src) in
                 assert_equal [] invariants;
                 assert_bool "unknown during invariant derivation must set complete=false"
                   (not complete))));
    "#149: nonlinear Lin.solve, hoistable_var, Smt scaling, and rational-vs-real soundness" >:: (fun () ->
        let open NumDefs in
        let n = VNam (Int_sort, "n") and m = VNam (Int_sort, "m")
        and k = VNam (Int_sort, "k") in
        let x = VNam (Num_sort, "x") and y = VNam (Num_sort, "y") in
        let xx = Mul [Lin (1, 1, x); Lin (1, 1, x)] in
        let mk_leaf = Checker.mk_leaf ~ctx:{ item = "t"; arm = None } ~what:"t" in
        (* Lin.solve isolates a degree-1 variable from k = n * m, not n from n * m = k. *)
        let form = Checker.Lin.of_term (Add [Lin (1, 1, k); Mul [Lin (-1, 1, n); Lin (1, 1, m)]]) in
        assert_bool "k is solvable from k - n*m = 0"
          (Option.is_some (Checker.Lin.solve (fun v -> v = k) form));
        assert_bool "n is not solvable from k - n*m = 0"
          (Option.is_none (Checker.Lin.solve (fun v -> v = n) form));
        (* hoistable_var inspects every factor: y = x*x with {x,y} flexible refuses. *)
        let y_eq_xx = mk_leaf (A (Num_atom (Eq (Lin (1, 1, y), xx, dummy_loc)))) in
        assert_equal None (Checker.hoistable_var (vars_of_list [x; y]) y_eq_xx);
        assert_equal (Some y) (Checker.hoistable_var (VarSet.singleton y) y_eq_xx);
        (* Smt scaling clears product denominators once per monomial, not per factor. *)
        let prod = Mul [Lin (1, 2, n); Lin (1, 3, m)] in
        let smt_eq = Smt.num_atom (Eq (prod, Lin (1, 1, k), dummy_loc)) in
        assert_bool ("expected multiplier 6 once, got: " ^ smt_eq)
          (contains smt_eq "(* 6 |i_k|)" && not (contains smt_eq "36"));
        (* Rational-vs-real soundness: ∃x. x*x = 2 must NOT be accepted over Q;
           ∃x. x*x = -1 is refuted; ∀x. x*x >= 0 is accepted; ∀x. x*x <= 1 is undecided. *)
        let run_ob ob =
          let solver = Smt.start !Checker.solver_command
              ~rlimit:!Checker.rlimit ~timeout_ms:!Checker.timeout_ms in
          Fun.protect ~finally:(fun () -> Smt.close solver) (fun () ->
              Smt.declare solver (Smt.declare_types [Terms.tuple, []]);
              Checker.query solver ob ob.Checker.goal) in
        let ex_sqrt2 = {
          Checker.univ = []; prems = [];
          goal = Checker.Ex ([x], Checker.Atoms [mk_leaf (A (Num_atom (Eq (xx, Cst (2, 1), dummy_loc))))]);
        } in
        (match run_ob ex_sqrt2 with
         | Smt.Unknown _ -> ()
         | Smt.Unsat -> assert_failure "∃x:num. x*x = 2 must not be accepted (irrational witness)"
         | Smt.Sat -> assert_failure "unexpected Sat");
        let ex_neg1 = {
          Checker.univ = []; prems = [];
          goal = Checker.Ex ([x], Checker.Atoms [mk_leaf (A (Num_atom (Eq (xx, Cst (-1, 1), dummy_loc))))]);
        } in
        assert_equal Smt.Sat (run_ob ex_neg1);
        let univ_nonneg = {
          Checker.univ = [x]; prems = [];
          goal = Checker.Atoms [mk_leaf (A (Num_atom (Leq (Cst (0, 1), xx, dummy_loc))))];
        } in
        assert_equal Smt.Unsat (run_ob univ_nonneg);
        let univ_false = {
          Checker.univ = [x]; prems = [];
          goal = Checker.Atoms [mk_leaf (A (Num_atom (Leq (xx, Cst (1, 1), dummy_loc))))];
        } in
        (match run_ob univ_false with
         | Smt.Unknown _ -> ()
         | other -> assert_failure ("expected Unknown for nonlinear rational countermodel, got "
                                    ^ (match other with Smt.Sat -> "Sat" | Smt.Unsat -> "Unsat" | _ -> "")));
        (* Corrupted flatten (wrong return length n*m + 1) is definitely refuted by the checker. *)
        let bad_flatten = {|
datatype Vec : type * int
datacons VNil : ∀a. Vec (a, 0)
datacons VCons : ∀n, a[0 ≤ n]. a * Vec (a, n) ⟶ Vec (a, n + 1)
datatype Mat : type * int * int
datacons MNil : ∀m, a[0 ≤ m]. Mat (a, 0, m)
datacons MCons : ∀n, m, a[0 ≤ n ∧ 0 ≤ m]. Vec (a, m) * Mat (a, n, m) ⟶ Mat (a, n + 1, m)
let rec append : ∀n, m, a[0 ≤ n ∧ 0 ≤ m]. Vec (a, n) → Vec (a, m) → Vec (a, n + m) =
  function VNil -> (fun ys -> ys)
    | VCons (x, xs) -> (fun ys -> VCons (x, append xs ys))
let rec flatten : ∀n, m, a. Mat (a, n, m) → Vec (a, n * m + 1) =
  function MNil -> VNil
    | MCons (row, rest) -> append row (flatten rest)
|} in
        (match Checker.check_program (annotated bad_flatten) with
         | () -> assert_failure "corrupted flatten must be rejected"
         | exception Checker.Rejected { refuted = true; _ } -> ()
         | exception Checker.Rejected { refuted = false; msg; _ } ->
           assert_failure ("expected refuted, got undecided:\n" ^ msg)));

    "#257: Checker.query rational-vs-real guard sees opaque declarations" >:: (fun () ->
        let all_facts decls = SmtDecls.facts_of_summary (SmtDecls.analyze decls) in
        (* 1. Unit tests of [SmtDecls.analyze]. *)
        assert_equal SmtDecls.empty_facts (all_facts []);
        let linear_real = [
          "(define-fun |coeff| () Real 2.0)";
          "(define-fun |helper| ((x Real)) Bool (<= (* (- (/ 1.0 |coeff|)) x) 1.0))";
          "(define-fun |p| ((x Real) (n Int)) Bool \
             (let ((c (/ 1.0 |coeff|))) \
               (and (|helper| x) \
                    (<= (+ (* c x) (* |coeff| x) (/ x |coeff|) (to_real n)) (abs x)) \
                    (= (to_int x) n) (is_int x))))";
        ] in
        assert_equal SmtDecls.empty_facts (all_facts linear_real);
        let int_nonlinear = [
          "(define-fun |p_int| ((n Int) (m Int)) Bool \
             (forall ((k Int)) \
               (! (=> (= k (* n m)) \
                    (and ((_ divisible 2) (+ k (div n 2) (mod m 3))) (<= 0 k))) \
                  :weight 0)))";
        ] in
        assert_equal
          { SmtDecls.has_nonlinear_real = false; has_quantifier = true; has_real_quantifier = false }
          (all_facts int_nonlinear);
        let linear_real_quant = [
          "(define-fun |p| ((x Real)) Bool ( exists ((y Real)) (<= x y)))";
        ] in
        assert_equal
          { SmtDecls.has_nonlinear_real = false; has_quantifier = true; has_real_quantifier = true }
          (all_facts linear_real_quant);
        (* Scoped per-predicate facts: unused nonlinear helper does not taint a linear predicate,
           while a caller of that helper inherits its facts transitively. *)
        let scoped_summary = SmtDecls.analyze [
          "(define-fun |unused_sq| ((x Real)) Real (* x x))";
          "(define-fun |lin_p| ((x Real)) Bool (= (* 2.0 x) 1.0))";
          "(define-fun |bad_p| ((x Real)) Bool (= (|unused_sq| x) 2.0))";
        ] in
        assert_equal SmtDecls.empty_facts
          (SmtDecls.facts_for_pred scoped_summary "lin_p");
        assert_equal
          { SmtDecls.has_nonlinear_real = true; has_quantifier = false; has_real_quantifier = false }
          (SmtDecls.facts_for_pred scoped_summary "bad_p");
        (* Repeated constant squaring in nested [let]s stays bounded and does not blow up memory. *)
        let nested_squares =
          let rec chain i k body =
            if i > k then body
            else
              let prev = if i = 1 then "v0" else "v" ^ string_of_int (i - 1) in
              let cur = "v" ^ string_of_int i in
              Printf.sprintf "(let ((%s (* %s %s))) %s)" cur prev prev (chain (i + 1) k body) in
          "(define-fun |big| ((x Real)) Bool (let ((v0 1000000000.0)) "
          ^ chain 1 40 "(= (* v40 x) 1.0)" ^ "))" in
        assert_bool "over-cap folded Real constant falls back conservatively"
          (all_facts [nested_squares]).has_nonlinear_real;
        let nonlinear_cases = [
          "real product", ["(define-fun |p| ((x Real)) Bool (= (* x x) 2.0))"];
          "quoted mul", ["(define-fun |p| ((x |Real|)) Bool (= (|*| x x) 2.0))"];
          "mixed int*real", ["(define-fun |p| ((n Int) (x Real)) Bool (= (* (to_real n) x) 2.0))"];
          "let alias", ["(define-fun |p| ((x Real)) Bool (let ((y x)) (= (* x y) 2.0)))"];
          "parallel let shadow",
          ["(define-fun |p| ((x Real)) Bool (let ((x 2.0) (y x)) (= (* y y) 2.0)))"];
          "div by variable", ["(define-fun |p| ((x Real)) Bool (= (/ 2.0 x) x))"];
          "div by zero", ["(define-fun |p| ((x Real)) Bool (= (/ x 0.0) 1.0))"];
          "div by folded zero", ["(define-fun |p| ((x Real)) Bool (= (/ x (- 1.0 1.0)) 1.0))"];
          "div by nullary zero helper",
          ["(define-fun |z| () Real (- 1.0 1.0))";
           "(define-fun |p| ((x Real)) Bool (= (/ x |z|) 1.0))"];
          "helper real product",
          ["(define-fun |sq| ((x Real)) Real (* x x))";
           "(define-fun |p| ((x Real)) Bool (= (|sq| x) 2.0))"];
        ] in
        List.iter (fun (label, decls) ->
            let facts = all_facts decls in
            assert_bool (label ^ " must set has_nonlinear_real") facts.has_nonlinear_real)
          nonlinear_cases;
        let opaque_cases = [
          "unknown operator", ["(define-fun |p| ((x Real)) Bool (= (^ x 2.0) 2.0))"];
          "Ty field selector", ["(define-fun |p| ((t Ty)) Bool (<= 0.0 (|T_Num/1.0| t)))"];
          "named annotation", ["(define-fun |p| ((x Real)) Bool (! (= x 0.0) :named secret))"];
          "Z3 lambda array equality",
          ["(define-fun |p| ((n Int)) Bool \
              (not (= (lambda ((x Real)) (= (* x x) (to_real n))) \
                      (lambda ((x Real)) false))))"];
          "non-define-fun command", ["(assert true)"];
          "unclosed define-fun", ["(define-fun |p| ((x Real)) Bool (= (* x x) 2.0)"];
        ] in
        List.iter (fun (label, decls) ->
            assert_equal ~msg:label SmtDecls.unsafe_facts (all_facts decls))
          opaque_cases;

        (* 2. End-to-end [Checker.check_items ~declarations] checks across all branches of [query]. *)
        let saved_preds = Hashtbl.fold (fun k v acc -> (k, v) :: acc) Smt.predicates [] in
        Fun.protect
          ~finally:(fun () ->
              Hashtbl.reset Smt.predicates;
              List.iter (fun (k, v) -> Hashtbl.replace Smt.predicates k v) saved_preds)
          (fun () ->
              Hashtbl.reset Smt.predicates;
              Hashtbl.replace Smt.predicates 0 ("p_real", [Num_sort]);
              Hashtbl.replace Smt.predicates 1 ("p_int", [Int_sort]);
              let x = VNam (Num_sort, "x") and n = VNam (Int_sort, "n") in
              let mk_leaf = Checker.mk_leaf ~ctx:{ item = "t"; arm = None } ~what:"t" in
              let p_real_x = Smt.pred_atom 0 [TVar x] dummy_loc in
              let p_int_n = Smt.pred_atom 1 [TVar n] dummy_loc in
              let expect_undecided label substr decls items =
                match Checker.check_items ~declarations:decls items with
                | () -> assert_failure (label ^ ": expected undecided rejection, got accepted")
                | exception Checker.Rejected { refuted = false; msg; _ } ->
                  assert_bool (label ^ ": expected " ^ substr ^ " in:\n" ^ msg)
                    (contains msg substr)
                | exception Checker.Rejected { refuted = true; msg; _ } ->
                  assert_failure (label ^ ": expected undecided, got refuted:\n" ^ msg) in
              let sqrt2_def = ["(define-fun |p_real| ((x Real)) Bool (= (* x x) 2.0))"] in
              (* Closed existential with planted nonlinear Real witness -> undecided. *)
              expect_undecided "closed existential irrational witness"
                "nonlinear rational witness" sqrt2_def
                ["t", Checker.Ex ([x], Checker.Atoms [mk_leaf p_real_x])];
              (* Open existential under universal binder -> undecided before Z3. *)
              let n_nonneg = A (Num_atom (NumDefs.Leq (NumDefs.Cst (0, 1), NumDefs.Lin (1, 1, n), dummy_loc))) in
              expect_undecided "open existential irrational witness"
                "nonlinear rational existential" sqrt2_def
                ["t", Checker.All ([n], Checker.Imp ([n_nonneg],
                    Checker.Ex ([x], Checker.Atoms [mk_leaf p_real_x])))];
              (* Universal goal with irrational countermodel -> undecided (not false refutation). *)
              expect_undecided "universal irrational countermodel"
                "nonlinear rational countermodel" sqrt2_def
                ["t", Checker.All ([x], Checker.Imp ([p_real_x],
                    Checker.Atoms [mk_leaf (CFalse dummy_loc)]))];
              (* Quantifier-free unsatisfiable existential is still refuted. *)
              let neg1_def = ["(define-fun |p_real| ((x Real)) Bool (= (* x x) (- 1.0)))"] in
              (match Checker.check_items ~declarations:neg1_def
                       ["t", Checker.Ex ([x], Checker.Atoms [mk_leaf p_real_x])] with
               | () -> assert_failure "unsatisfiable x*x = -1 must be rejected"
               | exception Checker.Rejected { refuted = true; _ } -> ()
               | exception Checker.Rejected { refuted = false; msg; _ } ->
                 assert_failure ("expected refuted for x*x = -1, got undecided:\n" ^ msg));
              (* Quantifier-free universal valid nonlinear Real holds over Q too. *)
              let nonneg_def = ["(define-fun |p_real| ((x Real)) Bool (<= 0.0 (* x x)))"] in
              Checker.check_items ~declarations:nonneg_def
                ["t", Checker.All ([x], Checker.Atoms [mk_leaf p_real_x])];
              (* Quantified nonlinear Real hidden inside define-fun on an Int-only obligation:
                 positive [exists Real], premise [forall Real], and Z3 [lambda] array equality
                 must all be undecided. *)
              let n_eq_2 = A (Num_atom (NumDefs.Eq (NumDefs.Lin (1, 1, n), NumDefs.Cst (2, 1), dummy_loc))) in
              let hidden_ex =
                ["(define-fun |p_int| ((n Int)) Bool (exists ((x Real)) (= (* x x) (to_real n))))"] in
              expect_undecided "hidden exists Real in Int-only obligation"
                "nonlinear rational quantifier in declarations" hidden_ex
                ["t", Checker.All ([n], Checker.Imp ([n_eq_2], Checker.Atoms [mk_leaf p_int_n]))];
              let hidden_all =
                ["(define-fun |p_int| ((n Int)) Bool (forall ((x Real)) (not (= (* x x) (to_real n)))))"] in
              expect_undecided "hidden forall Real in premise of Int-only obligation"
                "nonlinear rational quantifier in declarations" hidden_all
                ["t", Checker.All ([n], Checker.Imp ([n_eq_2; p_int_n],
                    Checker.Atoms [mk_leaf (CFalse dummy_loc)]))];
              let hidden_lambda =
                ["(define-fun |p_int| ((n Int)) Bool \
                    (not (= (lambda ((x Real)) (= (* x x) (to_real n))) \
                            (lambda ((x Real)) false))))"] in
              expect_undecided "hidden Z3 lambda Real quantification in Int-only obligation"
                "nonlinear rational quantifier in declarations" hidden_lambda
                ["t", Checker.All ([n], Checker.Imp ([n_eq_2], Checker.Atoms [mk_leaf p_int_n]))];
              (* Neighbouring linear Real define-fun (using a nullary constant helper and
                 alongside an unused nonlinear helper) on closed existential is accepted. *)
              let linear_def = [
                "(define-fun |unused_sq| ((x Real)) Real (* x x))";
                "(define-fun |coeff| () Real 2.0)";
                "(define-fun |p_real| ((x Real)) Bool (= (* |coeff| x) 1.0))";
              ] in
              Checker.check_items ~declarations:linear_def
                ["t", Checker.Ex ([x], Checker.Atoms [mk_leaf p_real_x])]));

    "#28: order rejection classes, term-witness rule, multi-order replay, and sessions" >:: (fun () ->
        let expect_refuted label annot =
          match Checker.check_program annot with
          | () -> assert_failure (label ^ ": checker accepted unsound program")
          | exception Checker.Rejected { refuted = true; _ } -> ()
          | exception Checker.Rejected { refuted = false; msg; _ } ->
            assert_failure (label ^ ": expected refuted, got undecided:\n" ^ msg) in
        let lc = dummy_loc in

        (* 1. Dropped residual order guard. *)
        expect_refuted "dropped residual order guard" (annotated {|
order Public <= Secret
datatype Level : order
datacons LPublic : Level Public
datacons LSecret : Level Secret
datatype Sink : order
datacons MkSink : ∀o. Level o ⟶ Sink o
datatype Log
datacons Write : ∀o, p[o <= p]. Level o * Sink p ⟶ Log
let rec write_to : ∀o, p. Level o → Sink p → Log = fun lvl sink -> Write (lvl, sink)
|});

        (* 2. False order bound / unsound signature. *)
        expect_refuted "false order bound" (annotated {|
order Public <= Internal <= Secret, Internal <= Audit
datatype Level : order
datacons LSecret : Level Secret
datacons LAudit : Level Audit
let rec bad : Level Secret → Level Audit = fun x -> x
|});

        (* 3. Erased reachable assert false arm on Shared twin (bypassing inference). *)
        expect_refuted "erased reachable arm on Shared twin" (annotated {|
order Dev <= Shared, Ops <= Shared, Shared <= Lead, Shared <= Sre
datatype Level : order
datacons LDev : Level Dev
datacons LOps : Level Ops
datacons LShared : Level Shared
datacons LLead : Level Lead
datacons LSre : Level Sre
datatype Relay
datacons Relay : ∀q[Dev <= q && Ops <= q && q <= Lead && q <= Sre]. Level q ⟶ Relay
let rec no_relay : ∀a. Relay → a = function Relay _ -> assert false
|});

        (* 4. Uninhabited published scheme. *)
        expect_refuted "uninhabited published scheme" (annotated {|
order Public <= Secret
datatype Level : order
datacons LPublic : Level Public
datacons LSecret : Level Secret
let rec empty_sig : ∀o[Secret <= o && o <= Public]. Level o → Bool = fun _ -> True
|});

        (* 5. Undeclared constant in annot. *)
        let o = VNam (Order_sort, "o") in
        expect_refuted "undeclared constant in annot" [
          IOrderDecl (None, [["Low"; "High"]], lc);
          ITypConstr (None, CNam "Level", [Order_sort], None, lc);
          IValConstr (None, CNam "Bad", [o],
                      [A (Order_atom (OrderDefs.Leq (OrderDefs.Const "Missing", OrderDefs.OVar o, lc)))],
                      [], CNam "Level", [TVar o], Written, lc);
        ];

        (* 6. Duplicate IOrderDecl in annot. *)
        expect_refuted "duplicate IOrderDecl" [
          IOrderDecl (None, [["A"; "B"]], lc);
          IOrderDecl (None, [["C"; "D"]], lc);
        ];

        (* 7. Cyclic IOrderDecl in annot. *)
        expect_refuted "cyclic IOrderDecl" [
          IOrderDecl (None, [["A"; "B"]; ["B"; "A"]], lc);
        ];

        (* 8. Wrong / out-of-scope order witness (WEq). *)
        let w_annot = annotated {|
order Public <= Secret
datatype Box
datacons MkBox : ∀o[Secret <= o]. Bool ⟶ Box
let rec make_box : Bool → Box = fun b -> MkBox b
|} in
        let mk_loc = match List.rev w_annot with
          | ILetRecVal (_, _, Lam (_, [(_, _, Cons (CNam "MkBox", _, cloc))], _), _, _, _, _, _) :: _ -> cloc
          | _ -> assert_failure "expected MkBox call" in
        let bad_choices = {
          no_choices with
          uses = [("MkBox", mk_loc),
                  ([{ wvar = o; wdef = WEq (Alien (Order_term (OrderDefs.Const "Public"))) }], [])];
        } in
        let with_choices ch = List.map (function
            | ILetRecVal (d, x, e, s, t, _, p, l) -> ILetRecVal (d, x, e, s, t, ch, p, l)
            | item -> item) w_annot in
        expect_refuted "wrong constant order witness" (with_choices bad_choices);
        let good_choices = {
          no_choices with
          uses = [("MkBox", mk_loc),
                  ([{ wvar = o; wdef = WEq (Alien (Order_term (OrderDefs.Const "Secret"))) }], [])];
        } in
        Checker.check_program (with_choices good_choices);

        (* 9. Quantifier-order violation (∃o ∀p[o = p]). *)
        let p = VNam (Order_sort, "p") in
        let qv_item = "quant_viol",
          Checker.Ex ([o], Checker.All ([p], Checker.Atoms [{
            atom = A (Order_atom (OrderDefs.Eq (OrderDefs.OVar o, OrderDefs.OVar p, lc)));
            ctx = { item = "quant_viol"; arm = None };
            kind = Checker.Other;
            what = "order quantifier violation";
          }])) in
        (match Checker.check_items [qv_item] with
         | () -> assert_failure "expected quantifier violation rejection"
         | exception Checker.Rejected { refuted = true; _ } -> ()
         | exception Checker.Rejected { refuted = false; msg; _ } ->
           assert_failure ("expected refuted, got undecided:\n" ^ msg));

        (* 10. Finite-chain Between interpolation case: pointwise true in SMT,
           but no single term witness works, so the term-witness rule rejects it. *)
        let between_annot = annotated {|
order Low <= Mid <= High
datatype L : order
datacons LLow : L Low
datatype Between : order * order
datacons MkBetween : ∀o, p, q[Low <= q && o <= q && q <= p && q <= High]. L o * L p ⟶ Between (o, p)
let rec mk : ∀o, p[o <= High && Low <= p && o <= p]. L o → L p → Between (o, p) =
  fun x y -> MkBetween (x, y)
|} in
        (match Checker.check_program between_annot with
         | () -> assert_failure "Between interpolation must be rejected without a term witness"
         | exception Checker.Rejected { refuted = true; msg; _ } ->
           assert_bool ("expected term-witness message naming mk, got:\n" ^ msg)
             (contains msg "order existential requires a term witness" &&
              contains msg "the definition of mk")
         | exception Checker.Rejected { refuted = false; msg; _ } ->
           assert_failure ("expected refuted, got undecided:\n" ^ msg));

        (* 11. Multi-order replay in one process & session with unrelated earlier definition. *)
        let annot_a = annotated {|
order A <= B
datatype L : order
datacons LA : L A
datacons LB : L B
datatype Gate
datacons Mk : ∀o, p[o <= p]. L o * L p ⟶ Gate
let rec ok_a : Gate = Mk (LA, LB)
|} in
        let annot_b = annotated {|
order B <= A
datatype L : order
datacons LA : L A
datacons LB : L B
datatype Gate
datacons Mk : ∀o, p[o <= p]. L o * L p ⟶ Gate
let rec ok_b : Gate = Mk (LB, LA)
|} in
        Checker.check_program annot_a;
        Checker.check_program annot_b;
        (* Re-checking saved annot_a after annot_b must still use annot_a's order. *)
        Checker.check_program annot_a;

        (* Persistent session with unrelated earlier item before order-using item. *)
        let sess_annot = annotated {|
let rec id_bool : Bool → Bool = fun b -> b
order Low <= High
datatype L : order
datacons LLow : L Low
datacons LHigh : L High
datatype Gate
datacons Mk : ∀o, p[o <= p]. L o * L p ⟶ Gate
let rec ok_gate : Gate = Mk (LLow, LHigh)
|} in
        let decls = List.filter (function
            | IOrderDecl _ | ITypConstr _ | IPrimTyp _ | IValConstr _ | IPrimVal _ -> true
            | _ -> false) sess_annot in
        Checker.with_session ~declarations:decls (fun session ->
            List.iter (fun item ->
                Checker.check_candidate session [item];
                Checker.commit_items session [item]) sess_annot));
    "#189: parse_reason_unknown, classify_reason and failure_reason preserve solver reasons" >:: (fun () ->
        assert_equal ~printer:Fun.id "max. resource limit exceeded"
          (Smt.parse_reason_unknown "(:reason-unknown \"max. resource limit exceeded\")");
        assert_equal ~printer:Fun.id "timeout"
          (Smt.parse_reason_unknown "(:reason-unknown \"timeout\")");
        assert_equal ~printer:Fun.id "timeout"
          (Smt.parse_reason_unknown "( :reason-unknown \"timeout\" )");
        assert_equal ~printer:Fun.id "canceled"
          (Smt.parse_reason_unknown "(:reason-unknown \"canceled\")");
        assert_equal ~printer:Fun.id "push canceled"
          (Smt.parse_reason_unknown "(:reason-unknown \"push canceled\")");
        assert_equal ~printer:Fun.id "resourceout"
          (Smt.parse_reason_unknown "(:reason-unknown resourceout)");
        assert_equal ~printer:Fun.id "resource limits reached"
          (Smt.parse_reason_unknown "(:reason-unknown |resource limits reached|)");
        assert_equal ~printer:Fun.id "a \"quoted\" reason"
          (Smt.parse_reason_unknown "(:reason-unknown \"a \"\"quoted\"\" reason\")");
        assert_equal ~printer:Fun.id "(:reason-unknown incomplete)"
          (Smt.parse_reason_unknown "(:reason-unknown \"(:reason-unknown incomplete)\")");
        assert_equal ~printer:Fun.id "(:reason-unknown \"\")"
          (Smt.parse_reason_unknown "(:reason-unknown \"\")");
        assert_equal ~printer:Fun.id "(:reason-unknown \"a\" \"b\")"
          (Smt.parse_reason_unknown "(:reason-unknown \"a\" \"b\")");
        assert_equal ~printer:Fun.id "timeout"
          (Smt.parse_reason_unknown "timeout");
        assert_equal Smt.Resource_limit
          (Smt.classify_reason "max. resource limit exceeded");
        assert_equal Smt.Resource_limit
          (Smt.classify_reason "resource limits reached");
        assert_equal Smt.Resource_limit
          (Smt.classify_reason "resourceout");
        assert_equal Smt.Timeout
          (Smt.classify_reason "timeout");
        assert_equal Smt.Timeout
          (Smt.classify_reason "Time Limit Exceeded");
        assert_equal Smt.Ambiguous
          (Smt.classify_reason "canceled");
        assert_equal Smt.Ambiguous
          (Smt.classify_reason "push canceled");
        assert_equal Smt.Ambiguous
          (Smt.classify_reason "interrupted");
        assert_equal Smt.Ambiguous
          (Smt.classify_reason "timeout or resource limit");
        assert_equal Smt.Other
          (Smt.classify_reason "memout");
        assert_equal Smt.Other
          (Smt.classify_reason "incomplete");
        assert_equal Smt.Other
          (Smt.classify_reason "");
        assert_equal ~printer:Fun.id "" (Checker.failure_reason Smt.Sat);
        assert_equal ~printer:Fun.id
          " [the solver ran out of its resource limit: max. resource limit exceeded; see -check_rlimit]"
          (Checker.failure_reason (Smt.Unknown (Smt.Single "max. resource limit exceeded")));
        assert_equal ~printer:Fun.id
          " [the solver timed out: timeout; see -check_timeout]"
          (Checker.failure_reason (Smt.Unknown (Smt.Single "timeout")));
        assert_equal ~printer:Fun.id
          " [the solver stopped with an ambiguous reason: canceled; see -check_rlimit and -check_timeout]"
          (Checker.failure_reason (Smt.Unknown (Smt.Single "canceled")));
        assert_equal ~printer:Fun.id
          " [the solver answered unknown: (:reason-unknown incomplete)]"
          (Checker.failure_reason (Smt.Unknown (Smt.Single "(:reason-unknown incomplete)")));
        assert_equal ~printer:Fun.id
          " [the solver answered unknown: incomplete]"
          (Checker.failure_reason (Smt.Unknown (Smt.Single "incomplete")));
        assert_equal ~printer:Fun.id
          " [the solver answered unknown]"
          (Checker.failure_reason (Smt.Unknown (Smt.Single ""))));
    "#189: undecided checker diagnostics preserve raw reasons across solver replies" >:: (fun () ->
        let n = VNam (Int_sort, "n") in
        let mk_leaf c =
          Checker.mk_leaf ~ctx:{ item = "the definition of f"; arm = None }
            ~what:"requirement of need"
            (A (Num_atom (NumDefs.Leq (NumDefs.Cst (c, 1), NumDefs.Lin (1, 1, n), dummy_loc)))) in
        let single_item = ["f", Checker.All ([n], Checker.Atoms [mk_leaf 0])] in
        let multi_item = ["f", Checker.All ([n], Checker.Atoms [mk_leaf 0; mk_leaf 1])] in
        let run_with_reply reply items =
          let script = Filename.temp_file "invargent_mock_reason_" ".sh" in
          let oc = open_out script in
          Printf.fprintf oc
            "while IFS= read -r line; do\n\
             case \"$line\" in\n\
               '(echo \"ready\")') printf 'ready\\n' ;;\n\
               '(check-sat'*) printf 'unknown\\n' ;;\n\
               '(get-info :reason-unknown)') printf '%%s\\n' %s ;;\n\
               '(exit)') exit 0 ;;\n\
             esac\n\
             done\n"
            (Filename.quote reply);
          close_out oc;
          let saved_cmd = !Checker.solver_command
          and saved_rlimit = !Checker.rlimit
          and saved_timeout = !Checker.timeout_ms in
          Checker.solver_command := "/bin/sh " ^ script;
          Checker.rlimit := 1_000_000;
          Checker.timeout_ms := 10_000;
          Fun.protect
            ~finally:(fun () ->
                Checker.solver_command := saved_cmd;
                Checker.rlimit := saved_rlimit;
                Checker.timeout_ms := saved_timeout;
                if Sys.file_exists script then Sys.remove script)
            (fun () ->
                match Checker.check_items items with
                | () -> assert_failure ("expected undecided rejection for " ^ reply)
                | exception Checker.Rejected { refuted = false; msg; _ } -> msg
                | exception Checker.Rejected { refuted = true; msg; _ } ->
                  assert_failure ("expected undecided, got refuted:\n" ^ msg)) in
        let cases = [
          "(:reason-unknown \"max. resource limit exceeded\")",
          "[the solver ran out of its resource limit: max. resource limit exceeded; see -check_rlimit]",
          ["-check_timeout"; "ambiguous"];
          "(:reason-unknown resourceout)",
          "[the solver ran out of its resource limit: resourceout; see -check_rlimit]",
          ["-check_timeout"; "ambiguous"];
          "(:reason-unknown \"timeout\")",
          "[the solver timed out: timeout; see -check_timeout]",
          ["-check_rlimit"; "ambiguous"];
          "( :reason-unknown \"timeout\" )",
          "[the solver timed out: timeout; see -check_timeout]",
          ["-check_rlimit"; "ambiguous"];
          "(:reason-unknown \"canceled\")",
          "[the solver stopped with an ambiguous reason: canceled; see -check_rlimit and -check_timeout]",
          [];
          "(:reason-unknown \"push canceled\")",
          "[the solver stopped with an ambiguous reason: push canceled; see -check_rlimit and -check_timeout]",
          [];
          "(:reason-unknown \"(:reason-unknown incomplete)\")",
          "[the solver answered unknown: (:reason-unknown incomplete)]",
          ["-check_rlimit"; "-check_timeout"; "ambiguous"];
          "(:reason-unknown \"smt tactic failed to show goal to be sat/unsat (incomplete quantifiers)\")",
          "[the solver answered unknown: smt tactic failed to show goal to be sat/unsat (incomplete quantifiers)]",
          ["-check_rlimit"; "-check_timeout"; "ambiguous"];
        ] in
        List.iter (fun (reply, expected, forbidden) ->
            List.iter (fun items ->
                let msg = run_with_reply reply items in
                assert_bool ("expected [undecided] in:\n" ^ msg) (contains msg "[undecided]");
                assert_bool ("expected " ^ expected ^ " in:\n" ^ msg) (contains msg expected);
                List.iter (fun bad ->
                    assert_bool ("did not expect " ^ bad ^ " in:\n" ^ msg)
                      (not (contains msg bad)))
                  forbidden)
              [single_item; multi_item])
          cases);
    "#189: z3 resource limit and canceled, and the checker's expired deadline" >:: (fun () ->
        let iv name = VNam (Int_sort, name) in
        let lin c v = NumDefs.Lin (c, 1, v) in
        let leq a b = A (Num_atom (NumDefs.Leq (a, b, dummy_loc))) in
        let leaf what = Checker.mk_leaf ~ctx:{ item = "the definition of probe"; arm = None } ~what in
        let run_z3 ~rlimit ~timeout_ms items =
          let old_rlimit = !Checker.rlimit and old_timeout = !Checker.timeout_ms in
          Checker.rlimit := rlimit;
          Checker.timeout_ms := timeout_ms;
          Fun.protect
            ~finally:(fun () ->
                Checker.rlimit := old_rlimit;
                Checker.timeout_ms := old_timeout)
            (fun () ->
                match Checker.check_items items with
                | () -> assert_failure "expected undecided rejection from z3"
                | exception Checker.Rejected { refuted = false; msg; _ } -> msg
                | exception Checker.Rejected { refuted = true; msg; _ } ->
                  assert_failure ("expected undecided, got refuted:\n" ^ msg)) in
        (* 1. Quantified obligation with rlimit=1 hits z3's resource limit in qe,
           both with timeout=0 and under the default 10 s try-for wrapper. *)
        let a = iv "a" and b = iv "b" in
        let y1 = iv "y1" and y2 = iv "y2" and y3 = iv "y3" in
        let x1 = iv "x1" and x2 = iv "x2" and x3 = iv "x3" and x4 = iv "x4" in
        let zero = NumDefs.Cst (0, 1) in
        let q_goal =
          Checker.All ([a; b],
            Checker.Ex ([y1; y2; y3],
              Checker.All ([x1; x2; x3; x4],
                Checker.Imp ([leq zero (lin 1 x1); leq zero (lin 1 x2);
                              leq zero (lin 1 x3); leq zero (lin 1 x4)],
                  Checker.Atoms [
                    leaf "quantified bound"
                      (leq (NumDefs.Add [lin 2 x1; lin 3 x2; lin 5 y1])
                         (NumDefs.Add [lin 1 a; lin 1 b; lin 7 x3; lin 11 x4; lin 13 y2; lin 17 y3]))
                  ])))) in
        List.iter (fun timeout_ms ->
            let msg_rlimit = run_z3 ~rlimit:1 ~timeout_ms ["probe", q_goal] in
            assert_bool
              (Printf.sprintf "expected resource limit reason (timeout_ms=%d) in:\n%s"
                 timeout_ms msg_rlimit)
              (contains msg_rlimit "[undecided]"
               && contains msg_rlimit
                 "[the solver ran out of its resource limit: max. resource limit exceeded; see -check_rlimit]"
               && not (contains msg_rlimit "ambiguous")
               && not (contains msg_rlimit "-check_timeout")))
          [0; 10_000];
        (* 2. Quantifier-free obligation under incremental push with rlimit=1:
           z3 emits "canceled". With a wall-clock timeout it stays ambiguous;
           with timeout=0 only the resource limit can stop z3 (#482). *)
        let qf_goal =
          Checker.All ([x1; x2],
            Checker.Imp ([leq zero (lin 1 x1); leq zero (lin 1 x2)],
              Checker.Atoms [
                leaf "linear bound"
                  (leq zero (NumDefs.Add [lin 2 x1; lin 3 x2]))
              ])) in
        let msg_canceled_timed = run_z3 ~rlimit:1 ~timeout_ms:10_000 ["probe", qf_goal] in
        assert_bool ("expected ambiguous canceled reason with timeout>0 in:\n" ^ msg_canceled_timed)
          (contains msg_canceled_timed "[undecided]"
           && contains msg_canceled_timed
             "[the solver stopped with an ambiguous reason: canceled; see -check_rlimit and -check_timeout]");
        let msg_canceled_rlimit = run_z3 ~rlimit:1 ~timeout_ms:0 ["probe", qf_goal] in
        assert_bool ("expected resource-limit canceled reason with timeout=0 in:\n" ^ msg_canceled_rlimit)
          (contains msg_canceled_rlimit "[undecided]"
           && contains msg_canceled_rlimit
             "[the solver ran out of its resource limit: canceled; see -check_rlimit]"
           && not (contains msg_canceled_rlimit "ambiguous")
           && not (contains msg_canceled_rlimit "-check_timeout"));
        (* 3. Expired deadline in Checker.query produces a timeout diagnostic. *)
        let ob = List.hd (Checker.obligations_of ["probe", qf_goal]) in
        let solver = Smt.start !Checker.solver_command
            ~rlimit:!Checker.rlimit ~timeout_ms:!Checker.timeout_ms in
        Fun.protect ~finally:(fun () -> Smt.close solver) (fun () ->
            let ans = Checker.query ~deadline:(Unix.gettimeofday () -. 1.) solver ob ob.Checker.goal in
            assert_equal (Smt.Unknown (Smt.Single "timeout")) ans;
            let detail, _, refuted =
              Checker.diagnose_failure ~budget:(Checker.new_diag_budget 0) solver ob ans in
            assert_bool "deadline timeout must not be refuted" (not refuted);
            assert_bool ("expected timeout diagnostic in:\n" ^ detail)
              (contains detail "[the solver timed out: timeout; see -check_timeout]"
               && not (contains detail "-check_rlimit")
               && not (contains detail "ambiguous"))));
    "#265: quantified portfolio preserves per-step unknown reasons and combines classifications" >:: (fun () ->
        (* 1. Join-semilattice table for combine_unknown_kind. *)
        let kind_str = function
          | Smt.Resource_limit -> "Resource_limit"
          | Smt.Timeout -> "Timeout"
          | Smt.Ambiguous -> "Ambiguous"
          | Smt.Other -> "Other" in
        let table = [
          Smt.Other, Smt.Other, Smt.Other;
          Smt.Other, Smt.Resource_limit, Smt.Resource_limit;
          Smt.Other, Smt.Timeout, Smt.Timeout;
          Smt.Other, Smt.Ambiguous, Smt.Ambiguous;
          Smt.Resource_limit, Smt.Other, Smt.Resource_limit;
          Smt.Resource_limit, Smt.Resource_limit, Smt.Resource_limit;
          Smt.Resource_limit, Smt.Timeout, Smt.Ambiguous;
          Smt.Resource_limit, Smt.Ambiguous, Smt.Ambiguous;
          Smt.Timeout, Smt.Other, Smt.Timeout;
          Smt.Timeout, Smt.Resource_limit, Smt.Ambiguous;
          Smt.Timeout, Smt.Timeout, Smt.Timeout;
          Smt.Timeout, Smt.Ambiguous, Smt.Ambiguous;
          Smt.Ambiguous, Smt.Other, Smt.Ambiguous;
          Smt.Ambiguous, Smt.Resource_limit, Smt.Ambiguous;
          Smt.Ambiguous, Smt.Timeout, Smt.Ambiguous;
          Smt.Ambiguous, Smt.Ambiguous, Smt.Ambiguous;
        ] in
        List.iter (fun (a, b, expected) ->
            assert_equal ~printer:kind_str expected (Smt.combine_unknown_kind a b))
          table;
        (* 2. classify_unknown, format_unknown_reason, and Checker.failure_reason on portfolios. *)
        let u t r = Smt.Step_unknown (t, r) and s t = Smt.Step_skipped t in
        let portfolio_cases = [
          [],
          Smt.Other, "",
          " [the solver answered unknown]";
          [u "qsat" ""; u "qe" ""],
          Smt.Other, "",
          " [the solver answered unknown]";
          [u "qsat" "max. resource limit exceeded"; u "qe" "max. resource limit exceeded"],
          Smt.Resource_limit, "max. resource limit exceeded",
          " [the solver ran out of its resource limit: max. resource limit exceeded; see -check_rlimit]";
          [u "qsat" "max. resource limit exceeded"; u "qe" "resourceout"],
          Smt.Resource_limit, "qsat: max. resource limit exceeded; qe: resourceout",
          " [the solver ran out of its resource limit: qsat: max. resource limit exceeded; qe: resourceout; see -check_rlimit]";
          [u "qsat" "timeout"; u "qe" "max. resource limit exceeded"],
          Smt.Ambiguous, "qsat: timeout; qe: max. resource limit exceeded",
          " [the solver stopped with an ambiguous reason: qsat: timeout; qe: max. resource limit exceeded; see -check_rlimit and -check_timeout]";
          [u "qsat" "max. resource limit exceeded"; u "qe" "timeout"],
          Smt.Ambiguous, "qsat: max. resource limit exceeded; qe: timeout",
          " [the solver stopped with an ambiguous reason: qsat: max. resource limit exceeded; qe: timeout; see -check_rlimit and -check_timeout]";
          [u "qsat" "canceled"; u "qe" "max. resource limit exceeded"],
          Smt.Ambiguous, "qsat: canceled; qe: max. resource limit exceeded",
          " [the solver stopped with an ambiguous reason: qsat: canceled; qe: max. resource limit exceeded; see -check_rlimit and -check_timeout]";
          [u "qsat" "max. resource limit exceeded"; u "qe" "incomplete"],
          Smt.Resource_limit, "qsat: max. resource limit exceeded; qe: incomplete",
          " [the solver ran out of its resource limit: qsat: max. resource limit exceeded; qe: incomplete; see -check_rlimit]";
          [u "qsat" "timeout"; u "qe" "incomplete"],
          Smt.Timeout, "qsat: timeout; qe: incomplete",
          " [the solver timed out: qsat: timeout; qe: incomplete; see -check_timeout]";
          [u "qsat" ""; u "qe" "timeout"],
          Smt.Timeout, "qsat: unknown; qe: timeout",
          " [the solver timed out: qsat: unknown; qe: timeout; see -check_timeout]";
          [u "qsat" "timeout"; s "qe"],
          Smt.Timeout, "qsat: timeout; qe: not run (deadline expired)",
          " [the solver timed out: qsat: timeout; qe: not run (deadline expired); see -check_timeout]";
          [u "qsat" "max. resource limit exceeded"; s "qe"],
          Smt.Ambiguous, "qsat: max. resource limit exceeded; qe: not run (deadline expired)",
          " [the solver stopped with an ambiguous reason: qsat: max. resource limit exceeded; qe: not run (deadline expired); see -check_rlimit and -check_timeout]";
          [u "default" "incomplete"; u "qsat" "timeout"; u "qe" "max. resource limit exceeded"],
          Smt.Ambiguous, "default: incomplete; qsat: timeout; qe: max. resource limit exceeded",
          " [the solver stopped with an ambiguous reason: default: incomplete; qsat: timeout; qe: max. resource limit exceeded; see -check_rlimit and -check_timeout]";
          [u "default" "incomplete"; u "qsat" "max. resource limit exceeded"; u "qe" "incomplete"],
          Smt.Resource_limit, "default: incomplete; qsat: max. resource limit exceeded; qe: incomplete",
          " [the solver ran out of its resource limit: default: incomplete; qsat: max. resource limit exceeded; qe: incomplete; see -check_rlimit]";
          [u "default" "incomplete"; u "qsat" "incomplete"; u "qe" "memout"],
          Smt.Other, "default: incomplete; qsat: incomplete; qe: memout",
          " [the solver answered unknown: default: incomplete; qsat: incomplete; qe: memout]";
        ] in
        List.iter (fun (steps, expected_kind, expected_fmt, expected_msg) ->
            let reason = Smt.Portfolio steps in
            assert_equal ~printer:kind_str expected_kind (Smt.classify_unknown reason);
            assert_equal ~printer:Fun.id expected_fmt (Smt.format_unknown_reason reason);
            assert_equal ~printer:Fun.id expected_msg (Checker.failure_reason (Smt.Unknown reason)))
          portfolio_cases;
        (* 3. Planted mock z3 solver exercising Smt.check and Checker.check_items across portfolio steps. *)
        let n = VNam (Int_sort, "n") and m = VNam (Int_sort, "m") in
        let lin v = NumDefs.Lin (1, 1, v) in
        let leq a b = A (Num_atom (NumDefs.Leq (a, b, dummy_loc))) in
        let mk_leaf =
          Checker.mk_leaf ~ctx:{ item = "the definition of p"; arm = None }
            ~what:"requirement of need" in
        (* Linear quantified obligation triggers 2-step portfolio: qsat, qe. *)
        let lin_q_item =
          ["p", Checker.All ([n], Checker.Ex ([m], Checker.Atoms [mk_leaf (leq (lin n) (lin m))]))] in
        (* Nonlinear integer quantified obligation triggers 3-step portfolio: default, qsat, qe. *)
        let nl_q_item =
          ["p", Checker.All ([n], Checker.Ex ([m],
             Checker.Atoms [mk_leaf (leq (lin n) (NumDefs.Mul [lin m; lin m]))]))] in
        let check_with_script script items =
          let saved_cmd = !Checker.solver_command
          and saved_rlimit = !Checker.rlimit
          and saved_timeout = !Checker.timeout_ms in
          Checker.solver_command := script;
          Checker.rlimit := 1_000_000;
          Checker.timeout_ms := 10_000;
          Fun.protect
            ~finally:(fun () ->
                Checker.solver_command := saved_cmd;
                Checker.rlimit := saved_rlimit;
                Checker.timeout_ms := saved_timeout)
            (fun () ->
                match Checker.check_items items with
                | () -> None
                | exception Checker.Rejected { refuted = false; msg; _ } -> Some msg
                | exception Checker.Rejected { refuted = true; msg; _ } ->
                  assert_failure ("expected undecided, got refuted:\n" ^ msg)) in
        let run_direct ~default_first script =
          let solver = Smt.start script ~rlimit:1000 ~timeout_ms:10_000 in
          Fun.protect ~finally:(fun () -> Smt.close solver) (fun () ->
              Smt.push solver;
              Smt.assert_ solver "true";
              let ans = Smt.check ~quantified:true ~default_first solver in
              Smt.pop solver;
              ans) in
        (* 3a. qsat timeout + qe resource limit -> Ambiguous, both steps survive. *)
        with_mock_solver
          ~qsat:("unknown", "(:reason-unknown \"timeout\")")
          ~qe:("unknown", "(:reason-unknown \"max. resource limit exceeded\")")
          (fun script ->
              assert_equal
                (Smt.Unknown (Smt.Portfolio [u "qsat" "timeout"; u "qe" "max. resource limit exceeded"]))
                (run_direct ~default_first:false script);
              match check_with_script script lin_q_item with
              | None -> assert_failure "expected undecided rejection"
              | Some msg ->
                assert_bool ("expected mixed ambiguous diagnostic in:\n" ^ msg)
                  (contains msg "[undecided]"
                   && contains msg "[the solver stopped with an ambiguous reason: qsat: timeout; qe: max. resource limit exceeded; see -check_rlimit and -check_timeout]"));
        (* 3b. qsat canceled + qe resource limit -> Ambiguous (earlier canceled not hidden). *)
        with_mock_solver
          ~qsat:("unknown", "(:reason-unknown \"canceled\")")
          ~qe:("unknown", "(:reason-unknown \"max. resource limit exceeded\")")
          (fun script ->
              assert_equal
                (Smt.Unknown (Smt.Portfolio [u "qsat" "canceled"; u "qe" "max. resource limit exceeded"]))
                (run_direct ~default_first:false script);
              match check_with_script script lin_q_item with
              | None -> assert_failure "expected undecided rejection"
              | Some msg ->
                assert_bool ("expected canceled+rlimit ambiguous diagnostic in:\n" ^ msg)
                  (contains msg "[undecided]"
                   && contains msg "[the solver stopped with an ambiguous reason: qsat: canceled; qe: max. resource limit exceeded; see -check_rlimit and -check_timeout]"));
        (* 3c. qsat resource limit + qe incomplete -> Resource_limit (not hidden by incomplete). *)
        with_mock_solver
          ~qsat:("unknown", "(:reason-unknown \"max. resource limit exceeded\")")
          ~qe:("unknown", "(:reason-unknown \"incomplete\")")
          (fun script ->
              assert_equal
                (Smt.Unknown (Smt.Portfolio [u "qsat" "max. resource limit exceeded"; u "qe" "incomplete"]))
                (run_direct ~default_first:false script);
              match check_with_script script lin_q_item with
              | None -> assert_failure "expected undecided rejection"
              | Some msg ->
                assert_bool ("expected rlimit diagnostic in:\n" ^ msg)
                  (contains msg "[undecided]"
                   && contains msg "[the solver ran out of its resource limit: qsat: max. resource limit exceeded; qe: incomplete; see -check_rlimit]"
                   && not (contains msg "-check_timeout")
                   && not (contains msg "ambiguous")));
        (* 3d. qsat bare timeout + qe incomplete -> Timeout. *)
        with_mock_solver
          ~qsat:("timeout", "")
          ~qe:("unknown", "(:reason-unknown \"incomplete\")")
          (fun script ->
              assert_equal
                (Smt.Unknown (Smt.Portfolio [u "qsat" "timeout"; u "qe" "incomplete"]))
                (run_direct ~default_first:false script);
              match check_with_script script lin_q_item with
              | None -> assert_failure "expected undecided rejection"
              | Some msg ->
                assert_bool ("expected timeout diagnostic in:\n" ^ msg)
                  (contains msg "[undecided]"
                   && contains msg "[the solver timed out: qsat: timeout; qe: incomplete; see -check_timeout]"
                   && not (contains msg "-check_rlimit")
                   && not (contains msg "ambiguous")));
        (* 3e. 3-step default_first portfolio preserves default, qsat, and qe in order. *)
        with_mock_solver
          ~default:("unknown", "(:reason-unknown \"incomplete\")")
          ~qsat:("unknown", "(:reason-unknown \"timeout\")")
          ~qe:("unknown", "(:reason-unknown \"max. resource limit exceeded\")")
          (fun script ->
              assert_equal
                (Smt.Unknown (Smt.Portfolio [
                     u "default" "incomplete";
                     u "qsat" "timeout";
                     u "qe" "max. resource limit exceeded";
                   ]))
                (run_direct ~default_first:true script);
              match check_with_script script nl_q_item with
              | None -> assert_failure "expected undecided rejection"
              | Some msg ->
                assert_bool ("expected 3-step ambiguous diagnostic in:\n" ^ msg)
                  (contains msg "[undecided]"
                   && contains msg "[the solver stopped with an ambiguous reason: default: incomplete; qsat: timeout; qe: max. resource limit exceeded; see -check_rlimit and -check_timeout]"));
        (* 3f. Uniform reasons preserve every step in Portfolio and format once. *)
        with_mock_solver
          ~qsat:("unknown", "(:reason-unknown \"max. resource limit exceeded\")")
          ~qe:("unknown", "(:reason-unknown \"max. resource limit exceeded\")")
          (fun script ->
              assert_equal
                (Smt.Unknown (Smt.Portfolio [
                     u "qsat" "max. resource limit exceeded";
                     u "qe" "max. resource limit exceeded";
                   ]))
                (run_direct ~default_first:false script);
              match check_with_script script lin_q_item with
              | None -> assert_failure "expected undecided rejection"
              | Some msg ->
                assert_bool ("expected collapsed uniform diagnostic in:\n" ^ msg)
                  (contains msg "[the solver ran out of its resource limit: max. resource limit exceeded; see -check_rlimit]"
                   && not (contains msg "qsat:")));
        (* 3g. Later step deciding Unsat still succeeds after earlier Unknown. *)
        with_mock_solver
          ~qsat:("unknown", "(:reason-unknown \"timeout\")")
          ~qe:("unsat", "")
          (fun script ->
              assert_equal Smt.Unsat (run_direct ~default_first:false script);
              assert_equal None (check_with_script script lin_q_item));
        (* 3h. Already-expired deadline on a quantified check returns Single timeout without calling the solver. *)
        with_mock_solver
          ~qsat:("unknown", "(:reason-unknown \"max. resource limit exceeded\")")
          ~qe:("unknown", "(:reason-unknown \"incomplete\")")
          (fun script ->
              let solver = Smt.start script ~rlimit:1000 ~timeout_ms:10_000 in
              Fun.protect ~finally:(fun () -> Smt.close solver) (fun () ->
                  let ans, lines = capture_solver_log (fun () ->
                      Smt.push solver;
                      Smt.assert_ solver "true";
                      let ans =
                        Smt.check ~quantified:true ~deadline:100.0 ~now:(fun () -> 101.0) solver in
                      Smt.pop solver;
                      ans) in
                  assert_equal (Smt.Unknown (Smt.Single "timeout")) ans;
                  let logged = String.concat "\n" lines in
                  assert_bool ("quantified solver was invoked:\n" ^ logged)
                    (not (contains logged "check-sat"))));
        (* 3i. Deadline expiring between qsat and qe skips qe deterministically and marks it Step_skipped. *)
        let run_mid_deadline ~qsat expected_steps expected_kind expected_msg =
          with_mock_solver ~qsat ~qe:("unsat", "") (fun script ->
              let solver = Smt.start script ~rlimit:1000 ~timeout_ms:10_000 in
              let ticks = ref [100.0; 102.0] in
              let fake_now () =
                match !ticks with
                | t :: rest -> ticks := rest; t
                | [] -> 102.0 in
              Fun.protect ~finally:(fun () -> Smt.close solver) (fun () ->
                  let ans, lines = capture_solver_log (fun () ->
                      Smt.push solver;
                      Smt.assert_ solver "true";
                      let ans =
                        Smt.check ~quantified:true ~deadline:101.0 ~now:fake_now solver in
                      Smt.pop solver;
                      ans) in
                  assert_equal (Smt.Unknown (Smt.Portfolio expected_steps)) ans;
                  assert_equal ~printer:kind_str expected_kind
                    (match ans with Smt.Unknown r -> Smt.classify_unknown r | _ -> assert false);
                  assert_equal ~printer:Fun.id expected_msg (Checker.failure_reason ans);
                  let logged = String.concat "\n" lines in
                  assert_bool ("expected qsat in log:\n" ^ logged) (contains logged "qsat");
                  assert_bool ("qe must not be invoked after deadline:\n" ^ logged)
                    (not (contains logged "(then qe smt)")))) in
        run_mid_deadline
          ~qsat:("unknown", "(:reason-unknown \"max. resource limit exceeded\")")
          [u "qsat" "max. resource limit exceeded"; s "qe"]
          Smt.Ambiguous
          " [the solver stopped with an ambiguous reason: qsat: max. resource limit exceeded; qe: not run (deadline expired); see -check_rlimit and -check_timeout]";
        run_mid_deadline
          ~qsat:("unknown", "(:reason-unknown \"timeout\")")
          [u "qsat" "timeout"; s "qe"]
          Smt.Timeout
          " [the solver timed out: qsat: timeout; qe: not run (deadline expired); see -check_timeout]";
        (* 3j. Non-z3 solver with quantified=true uses the single-step path and returns Single. *)
        with_mock_solver ~name:"other_smt" ~plain:("unknown", "(:reason-unknown resourceout)")
          (fun script_other ->
              let solver = Smt.start script_other ~rlimit:1000 ~timeout_ms:10_000 in
              Fun.protect ~finally:(fun () -> Smt.close solver) (fun () ->
                  Smt.push solver;
                  Smt.assert_ solver "true";
                  let ans = Smt.check ~quantified:true solver in
                  Smt.pop solver;
                  assert_equal (Smt.Unknown (Smt.Single "resourceout")) ans)));

    "#482: canceled classification uses effective timeout and rlimit" >:: (fun () ->
        let kind_str = function
          | Smt.Resource_limit -> "Resource_limit"
          | Smt.Timeout -> "Timeout"
          | Smt.Ambiguous -> "Ambiguous"
          | Smt.Other -> "Other" in
        (* 1. Unit classification of canceled and explicit reasons across limit settings. *)
        List.iter (fun reason ->
            assert_equal ~printer:kind_str Smt.Resource_limit
              (Smt.classify_reason ~timeout_ms:0 reason);
            assert_equal ~printer:kind_str Smt.Resource_limit
              (Smt.classify_reason ~timeout_ms:0 ~rlimit:1 reason);
            assert_equal ~printer:kind_str Smt.Ambiguous
              (Smt.classify_reason ~timeout_ms:10_000 ~rlimit:1 reason);
            assert_equal ~printer:kind_str Smt.Timeout
              (Smt.classify_reason ~timeout_ms:10_000 ~rlimit:0 reason);
            assert_equal ~printer:kind_str Smt.Other
              (Smt.classify_reason ~timeout_ms:0 ~rlimit:0 reason))
          ["canceled"; "push canceled"; "cancelled"; "interrupted"];
        assert_equal ~printer:kind_str Smt.Timeout
          (Smt.classify_reason ~timeout_ms:0 "timeout");
        assert_equal ~printer:kind_str Smt.Resource_limit
          (Smt.classify_reason ~timeout_ms:0 ~rlimit:0 "max. resource limit exceeded");
        assert_equal ~printer:kind_str Smt.Ambiguous
          (Smt.classify_reason ~timeout_ms:0 "timeout or resource limit");
        assert_equal ~printer:kind_str Smt.Other
          (Smt.classify_reason ~timeout_ms:0 "incomplete");
        assert_equal ~printer:Fun.id
          " [the solver ran out of its resource limit: canceled; see -check_rlimit]"
          (Checker.failure_reason ~timeout_ms:0 (Smt.Unknown (Smt.Single "canceled")));
        assert_equal ~printer:Fun.id
          " [the solver timed out: canceled; see -check_timeout]"
          (Checker.failure_reason ~timeout_ms:10_000 ~rlimit:0 (Smt.Unknown (Smt.Single "canceled")));
        assert_equal ~printer:Fun.id
          " [the solver answered unknown: canceled]"
          (Checker.failure_reason ~timeout_ms:0 ~rlimit:0 (Smt.Unknown (Smt.Single "canceled")));
        (* 2. Portfolio classification and formatting under timeout=0 and rlimit=0. *)
        let u t r = Smt.Step_unknown (t, r) and s t = Smt.Step_skipped t in
        let r_canceled_rlimit =
          Smt.Portfolio [u "qsat" "canceled"; u "qe" "max. resource limit exceeded"] in
        assert_equal ~printer:kind_str Smt.Resource_limit
          (Smt.classify_unknown ~timeout_ms:0 r_canceled_rlimit);
        assert_equal ~printer:Fun.id
          " [the solver ran out of its resource limit: qsat: canceled; qe: max. resource limit exceeded; see -check_rlimit]"
          (Checker.failure_reason ~timeout_ms:0 (Smt.Unknown r_canceled_rlimit));
        let r_canceled_incomplete =
          Smt.Portfolio [u "default" "canceled"; u "qsat" "canceled"; u "qe" "incomplete"] in
        assert_equal ~printer:kind_str Smt.Resource_limit
          (Smt.classify_unknown ~timeout_ms:0 r_canceled_incomplete);
        assert_equal ~printer:kind_str Smt.Timeout
          (Smt.classify_unknown ~timeout_ms:10_000 ~rlimit:0 r_canceled_incomplete);
        assert_equal ~printer:kind_str Smt.Other
          (Smt.classify_unknown ~timeout_ms:0 ~rlimit:0 r_canceled_incomplete);
        assert_equal ~printer:kind_str Smt.Ambiguous
          (Smt.classify_unknown ~timeout_ms:0
             (Smt.Portfolio [u "qsat" "canceled"; u "qe" "timeout"]));
        assert_equal ~printer:kind_str Smt.Ambiguous
          (Smt.classify_unknown ~timeout_ms:0
             (Smt.Portfolio [u "qsat" "canceled"; s "qe"]));
        (* 3. End-to-end mock z3 runs through Checker.check_items. *)
        let check_undecided ~script ~rlimit ~timeout_ms ?(order = OrderDefs.empty_poset) items =
          let saved_cmd = !Checker.solver_command
          and saved_rlimit = !Checker.rlimit
          and saved_timeout = !Checker.timeout_ms in
          Checker.solver_command := script;
          Checker.rlimit := rlimit;
          Checker.timeout_ms := timeout_ms;
          Fun.protect
            ~finally:(fun () ->
                Checker.solver_command := saved_cmd;
                Checker.rlimit := saved_rlimit;
                Checker.timeout_ms := saved_timeout)
            (fun () ->
                match Checker.check_items ~order items with
                | () -> assert_failure "expected undecided rejection"
                | exception Checker.Rejected { refuted = false; msg; _ } -> msg
                | exception Checker.Rejected { refuted = true; msg; _ } ->
                  assert_failure ("expected undecided, got refuted:\n" ^ msg)) in
        let run_custom_mock ~name ~body ~rlimit ~timeout_ms ?order items =
          let dir = Filename.temp_dir "invargent_mock_482_" "" in
          let script = Filename.concat dir name in
          Out_channel.with_open_text script (fun oc -> output_string oc body);
          Unix.chmod script 0o755;
          Fun.protect
            ~finally:(fun () ->
                if Sys.file_exists script then Sys.remove script;
                if Sys.file_exists dir then Unix.rmdir dir)
            (fun () -> check_undecided ~script ~rlimit ~timeout_ms ?order items) in
        let n = VNam (Int_sort, "n") and m = VNam (Int_sort, "m") in
        let lin v = NumDefs.Lin (1, 1, v) in
        let leq a b = A (Num_atom (NumDefs.Leq (a, b, dummy_loc))) in
        let mk_leaf =
          Checker.mk_leaf ~ctx:{ item = "the definition of p"; arm = None }
            ~what:"requirement of need" in
        let q_item =
          ["p", Checker.All ([n], Checker.Ex ([m], Checker.Atoms [mk_leaf (leq (lin n) (lin m))]))] in
        let qf_item =
          ["p", Checker.All ([n], Checker.Atoms [mk_leaf (leq (NumDefs.Cst (0, 1)) (lin n))])] in
        let msg_p0 =
          with_mock_solver
            ~qsat:("unknown", "(:reason-unknown \"canceled\")")
            ~qe:("unknown", "(:reason-unknown \"max. resource limit exceeded\")")
            (fun script -> check_undecided ~script ~rlimit:1000 ~timeout_ms:0 q_item) in
        assert_bool ("expected portfolio resource-limit diagnostic in:\n" ^ msg_p0)
          (contains msg_p0 "[undecided]"
           && contains msg_p0
             "[the solver ran out of its resource limit: qsat: canceled; qe: max. resource limit exceeded; see -check_rlimit]"
           && not (contains msg_p0 "ambiguous")
           && not (contains msg_p0 "-check_timeout"));
        let check_plain_canceled ~name ~rlimit ~timeout_ms =
          with_mock_solver ~name ~plain:("unknown", "(:reason-unknown \"canceled\")")
            (fun script -> check_undecided ~script ~rlimit ~timeout_ms qf_item) in
        let msg_t_only = check_plain_canceled ~name:"z3" ~rlimit:0 ~timeout_ms:10_000 in
        assert_bool ("expected timeout-only diagnostic in:\n" ^ msg_t_only)
          (contains msg_t_only "[undecided]"
           && contains msg_t_only "[the solver timed out: canceled; see -check_timeout]"
           && not (contains msg_t_only "ambiguous")
           && not (contains msg_t_only "-check_rlimit"));
        let msg_none = check_plain_canceled ~name:"z3" ~rlimit:0 ~timeout_ms:0 in
        assert_bool ("expected neutral unknown diagnostic in:\n" ^ msg_none)
          (contains msg_none "[undecided]"
           && contains msg_none "[the solver answered unknown: canceled]"
           && not (contains msg_none "ambiguous")
           && not (contains msg_none "-check_rlimit")
           && not (contains msg_none "-check_timeout"));
        (* cvc5 also has configured limits, while unknown backends stay Ambiguous. *)
        let msg_cvc5 = check_plain_canceled ~name:"cvc5" ~rlimit:1000 ~timeout_ms:0 in
        assert_bool ("expected resource-limit diagnostic for cvc5 in:\n" ^ msg_cvc5)
          (contains msg_cvc5 "[undecided]"
           && contains msg_cvc5 "[the solver ran out of its resource limit: canceled; see -check_rlimit]"
           && not (contains msg_cvc5 "ambiguous")
           && not (contains msg_cvc5 "-check_timeout"));
        let msg_other = check_plain_canceled ~name:"other_smt" ~rlimit:1000 ~timeout_ms:0 in
        assert_bool ("expected ambiguous diagnostic for unknown backend in:\n" ^ msg_other)
          (contains msg_other "[undecided]"
           && contains msg_other
             "[the solver stopped with an ambiguous reason: canceled; see -check_rlimit and -check_timeout]");
        (* 4. Term-witness check returning canceled under timeout=0 reports resource limit. *)
        let order = match OrderDefs.build_poset [["Low"; "Mid"; "High"]] with
          | Ok p -> p
          | Error msg -> assert_failure msg in
        let o = VNam (Order_sort, "o") and p = VNam (Order_sort, "p") and q = VNam (Order_sort, "q") in
        let oleq a b = A (Order_atom (OrderDefs.Leq (a, b, dummy_loc))) in
        let low = OrderDefs.Const "Low" and high = OrderDefs.Const "High" in
        let ov v = OrderDefs.OVar v in
        let witness_item =
          ["mk", Checker.All ([o; p],
             Checker.Imp ([oleq (ov o) high; oleq low (ov p); oleq (ov o) (ov p)],
               Checker.Ex ([q],
                 Checker.Atoms [
                   mk_leaf (oleq low (ov q));
                   mk_leaf (oleq (ov o) (ov q));
                   mk_leaf (oleq (ov q) (ov p));
                   mk_leaf (oleq (ov q) high);
                 ])))] in
        let witness_mock =
          "#!/bin/sh\n\
           n=0\n\
           while IFS= read -r line; do\n\
             case \"$line\" in\n\
               '(echo \"ready\")') printf 'ready\\n' ;;\n\
               '(check-sat'*)\n\
                 n=$((n + 1))\n\
                 if [ \"$n\" -eq 1 ]; then printf 'unsat\\n'; else printf 'unknown\\n'; fi ;;\n\
               '(get-info :reason-unknown)') printf '(:reason-unknown \"canceled\")\\n' ;;\n\
               '(exit)') exit 0 ;;\n\
             esac\n\
           done\n" in
        let msg_w =
          run_custom_mock ~name:"z3" ~body:witness_mock ~rlimit:1000 ~timeout_ms:0 ~order witness_item in
        assert_bool ("expected term-witness resource-limit diagnostic in:\n" ^ msg_w)
          (contains msg_w "[undecided]"
           && contains msg_w "order existential requires a term witness"
           && contains msg_w "[the solver ran out of its resource limit: canceled; see -check_rlimit]"
           && not (contains msg_w "ambiguous")
           && not (contains msg_w "-check_timeout"));
        let msg_w_other =
          run_custom_mock ~name:"other_smt" ~body:witness_mock ~rlimit:1000 ~timeout_ms:0 ~order witness_item in
        assert_bool ("expected term-witness ambiguous diagnostic for unknown backend in:\n" ^ msg_w_other)
          (contains msg_w_other "[undecided]"
           && contains msg_w_other "order existential requires a term witness"
           && contains msg_w_other
             "[the solver stopped with an ambiguous reason: canceled; see -check_rlimit and -check_timeout]"));

    "#26: lattice rejection classes, open-world semantics, per-item inhabitation, and Boolean-complement trap" >:: (fun () ->
        let expect_refuted label expected_sub annot =
          match Checker.check_program annot with
          | () -> assert_failure (label ^ ": checker accepted unsound program")
          | exception Checker.Rejected { refuted = true; msg; _ } ->
            assert_bool (label ^ ": expected substring " ^ expected_sub ^ " in:\n" ^ msg)
              (contains msg expected_sub)
          | exception Checker.Rejected { refuted = false; msg; _ } ->
            assert_failure (label ^ ": expected refuted, got undecided:\n" ^ msg) in
        let lc = dummy_loc in
        let e = VNam (Lattice_sort, "e") in
        let h = VNam (Lattice_sort, "h") in

        (* 1. Dropped residual lattice guard. *)
        expect_refuted "dropped lattice guard" "requirement of need_io" (annotated {|
lattice IO, Exn
datatype Eff : lattice
datacons DoIO : Eff IO
datacons DoExn : Eff Exn
external let need_io : ∀e[IO <= e]. Eff e → Bool = "fun _ -> true"
let rec bad : ∀e. Eff e → Bool = fun x -> need_io x
|});

        (* 2. False upper bound: e <= IO from e <= IO join Exn. *)
        expect_refuted "false lattice bound e <= IO from e <= IO join Exn"
          "requirement of need_io_only" (annotated {|
lattice IO, Exn
datatype Eff : lattice
external let need_io_only : ∀e[e <= IO]. Eff e → Bool = "fun _ -> true"
let rec bad : ∀e[e <= IO \/ Exn]. Eff e → Bool = fun x -> need_io_only x
|});

        (* 3. Unentailed meet-bottom: A meet B <= Bot does not follow from true. *)
        expect_refuted "unentailed A meet B <= Bot" "requirement of need_disjoint" (annotated {|
lattice A, B
datatype Cap : lattice
external let need_disjoint : ∀e[A /\ B <= \bot]. Cap e → Bool = "fun _ -> true"
let rec bad : ∀e. Cap e → Bool = fun x -> need_disjoint x
|});

        (* 4. Unentailed top-below-constant: Top <= A does not follow from true under lattice A. *)
        expect_refuted "unentailed Top <= A under lattice A" "requirement of need_top" (annotated {|
lattice A
datatype Cap : lattice
external let need_top : ∀e[\top <= A]. Cap e → Bool = "fun _ -> true"
let rec bad : ∀e. Cap e → Bool = fun x -> need_top x
|});

        (* 5a. Reachable assert false on lattice Relay (bypassing inference). *)
        expect_refuted "reachable assert false on lattice Relay" "assert false" (annotated {|
lattice Dev <= Lead, Dev <= Sre, Ops <= Lead, Ops <= Sre
datatype Level : lattice
datacons LDev : Level Dev
datacons LOps : Level Ops
datacons LLead : Level Lead
datacons LSre : Level Sre
datatype Relay
datacons Relay : ∀e[Dev <= e && Ops <= e && e <= Lead && e <= Sre]. Level e ⟶ Relay
let rec no_relay : ∀a. Relay → a = function Relay _ -> assert false
|});

        (* 5b. Reachable assert false under Top <= A with single generator lattice A. *)
        expect_refuted "reachable assert false under Top <= A with lattice A" "assert false" (annotated {|
lattice A
datatype Cap : lattice
datacons CA : Cap A
datatype OnlyTop
datacons MkTop : ∀e[\top <= A]. Cap e ⟶ OnlyTop
let rec no_top : ∀a. OnlyTop → a = function MkTop _ -> assert false
|});

        (* 6. Ground inhabitation of [A meet B = Bot]: accepted BEFORE [lattice Sub <= A, Sub <= B],
           rejected AFTER, in both batch check_program and persistent session.
           Test both [∀a[A /\ B = \bot]. a → a] (where [miniscope] strips unused [a],
           leaving [SatEx ([], ...)]) and an AST scheme with [vs = []]. *)
        let inhab_before = annotated {|
lattice A, B
let rec ok_before : ∀a[A /\ B = \bot]. a → a = fun b -> b
lattice Sub <= A, Sub <= B
let rec ok_after : Bool → Bool = fun b -> b
|} in
        Checker.check_program inhab_before;
        let decls_before = List.filter (function
            | IOrderDecl _ | ITypConstr _ | IPrimTyp _ | IValConstr _ | IPrimVal _ -> true
            | _ -> false) inhab_before in
        Checker.with_session ~declarations:decls_before (fun session ->
            List.iter (fun item ->
                Checker.check_candidate session [item];
                Checker.commit_items session [item]) inhab_before);

        let inhab_after = annotated {|
lattice A, B
lattice Sub <= A, Sub <= B
let rec bad_after : ∀a[A /\ B = \bot]. a → a = fun b -> b
|} in
        expect_refuted "ground A meet B = Bot uninhabited after Sub <= A, Sub <= B"
          "satisfiability of the type of bad_after" inhab_after;
        let ground_vs_empty_before = [
          ILatticeDecl (None, [["A"]; ["B"]], lc);
          ILetRecVal (None, "g_ok", Lam (None, [(PVar ("x", lc), [], Var ("x", lc))], lc),
                      ([], [A (Lattice_atom (LatticeDefs.Eq (
                           LatticeDefs.Meet (LatticeDefs.Const "A", LatticeDefs.Const "B"),
                           LatticeDefs.Bot, lc)))],
                       Fun (TCons (booltype, []), TCons (booltype, []))),
                      [], no_choices, Written, lc);
        ] in
        Checker.check_program ground_vs_empty_before;
        let ground_vs_empty_after =
          ILatticeDecl (None, [["A"]; ["B"]], lc)
          :: ILatticeDecl (None, [["Sub"; "A"]; ["Sub"; "B"]], lc)
          :: List.tl ground_vs_empty_before in
        expect_refuted "ground vs=[] A meet B = Bot uninhabited after Sub"
          "satisfiability of the type of g_ok" ground_vs_empty_after;
        let decls_after = List.filter (function
            | IOrderDecl _ | ITypConstr _ | IPrimTyp _ | IValConstr _ | IPrimVal _ -> true
            | _ -> false) inhab_after in
        (match
           Checker.with_session ~declarations:decls_after (fun session ->
               List.iter (fun item ->
                   Checker.check_candidate session [item];
                   Checker.commit_items session [item]) inhab_after)
         with
         | () -> assert_failure "persistent session must reject ground A meet B = Bot after Sub"
         | exception Checker.Rejected { refuted = true; msg; _ } ->
           assert_bool ("expected satisfiability rejection in session, got:\n" ^ msg)
             (contains msg "satisfiability of the type of bad_after")
         | exception Checker.Rejected { refuted = false; msg; _ } ->
           assert_failure ("expected refuted in session, got undecided:\n" ^ msg));

        (* 7. Invalid annotated extension (relates earlier constants or introduces a cycle). *)
        expect_refuted "annotated extension relating earlier constants"
          "relates earlier constants A and B" [
          ILatticeDecl (None, [["A"]; ["B"]], lc);
          ILatticeDecl (None, [["A"; "Mid"; "B"]], lc);
        ];
        expect_refuted "annotated cyclic lattice extension"
          "Cycle in lattice declaration" [
          ILatticeDecl (None, [["A"; "B"]], lc);
          ILatticeDecl (None, [["B"; "A"]], lc);
        ];

        (* 8. Undeclared constant nested inside compound Join/Meet in annot. *)
        expect_refuted "undeclared nested constant in compound Join"
          "Undeclared lattice constant Missing" [
          ILatticeDecl (None, [["A"]], lc);
          ITypConstr (None, CNam "Eff", [Lattice_sort], None, lc);
          IValConstr (None, CNam "Bad", [e],
                      [A (Lattice_atom (LatticeDefs.Leq (
                           LatticeDefs.LVar e,
                           LatticeDefs.Join (LatticeDefs.Const "A", LatticeDefs.Const "Missing"), lc)))],
                      [], CNam "Eff", [TVar e], Written, lc);
        ];

        (* 9. Compound Join witness (Dev join Ops) accepted; wrong/undeclared witness rejected. *)
        let w_annot = annotated {|
lattice Dev <= Lead, Dev <= Sre, Ops <= Lead, Ops <= Sre
datatype RelayBox
datacons MkRelay : ∀e[Dev <= e && Ops <= e && e <= Lead && e <= Sre]. Bool ⟶ RelayBox
let rec mk_relay : Bool → RelayBox = fun b -> MkRelay b
|} in
        let mk_loc = match List.rev w_annot with
          | ILetRecVal (_, _, Lam (_, [(_, _, Cons (CNam "MkRelay", _, cloc))], _), _, _, _, _, _) :: _ -> cloc
          | _ -> assert_failure "expected MkRelay call" in
        let with_choices ch = List.map (function
            | ILetRecVal (d, x, expr, s, t, _, p, l) -> ILetRecVal (d, x, expr, s, t, ch, p, l)
            | item -> item) w_annot in
        let good_join = {
          no_choices with
          uses = [("MkRelay", mk_loc),
                  ([{ wvar = e;
                      wdef = WEq (Alien (Lattice_term (
                          LatticeDefs.Join (LatticeDefs.Const "Dev", LatticeDefs.Const "Ops")))) }], [])];
        } in
        Checker.check_program (with_choices good_join);
        let bad_const = {
          no_choices with
          uses = [("MkRelay", mk_loc),
                  ([{ wvar = e; wdef = WEq (Alien (Lattice_term (LatticeDefs.Const "Dev"))) }], [])];
        } in
        expect_refuted "wrong constant lattice witness"
          "requirement of MkRelay" (with_choices bad_const);
        let bad_undecl = {
          no_choices with
          uses = [("MkRelay", mk_loc),
                  ([{ wvar = e;
                      wdef = WEq (Alien (Lattice_term (
                          LatticeDefs.Join (LatticeDefs.Const "Dev", LatticeDefs.Const "Ghost")))) }], [])];
        } in
        expect_refuted "undeclared constant in compound witness"
          "Undeclared lattice constant Ghost" (with_choices bad_undecl);
        let bad_scope = {
          no_choices with
          uses = [("MkRelay", mk_loc),
                  ([{ wvar = e; wdef = WEq (TVar h) }], [])];
        } in
        expect_refuted "out-of-scope variable in lattice witness"
          "witness for MkRelay is malformed" (with_choices bad_scope);

        (* 10. Quantifier-order violation (∃e ∀h[e = h]). *)
        let qv_item = "lat_quant_viol",
          Checker.Ex ([e], Checker.All ([h], Checker.Atoms [{
            atom = A (Lattice_atom (LatticeDefs.Eq (LatticeDefs.LVar e, LatticeDefs.LVar h, lc)));
            ctx = { item = "lat_quant_viol"; arm = None };
            kind = Checker.Other;
            what = "lattice quantifier violation";
          }])) in
        (match Checker.check_items [qv_item] with
         | () -> assert_failure "expected lattice quantifier violation rejection"
         | exception Checker.Rejected { refuted = true; msg; _ } ->
           assert_bool ("expected quantifier violation message, got:\n" ^ msg)
             (contains msg "lattice quantifier violation")
         | exception Checker.Rejected { refuted = false; msg; _ } ->
           assert_failure ("expected refuted, got undecided:\n" ^ msg));

        (* 11. Boolean-complement trap: ∀e. ∃h. (Top <= e join h /\ e meet h <= Bot)
           holds in every BitVec Boolean algebra, yet fails in distributive lattices;
           the term-witness rule must reject it with refuted = true. *)
        let comp_annot = annotated {|
lattice A <= B <= C
datatype L : lattice
datatype Comp : lattice
datacons MkComp : ∀e, h[\top <= e \/ h && e /\ h <= \bot]. L e ⟶ Comp e
let rec mk_comp : ∀e. L e → Comp e = fun x -> MkComp x
|} in
        (match Checker.check_program comp_annot with
         | () -> assert_failure "Boolean-complement existential must be rejected without a term witness"
         | exception Checker.Rejected { refuted = true; msg; _ } ->
           assert_bool ("expected lattice term-witness message naming mk_comp, got:\n" ^ msg)
             (contains msg "lattice existential requires a term witness" &&
              contains msg "the definition of mk_comp")
         | exception Checker.Rejected { refuted = false; msg; _ } ->
           assert_failure ("expected refuted for Boolean-complement trap, got undecided:\n" ^ msg)));
    "#474: lattice SatEx binds coordinates existentially in every obligation shape" >:: (fun () ->
        let expect_refuted label expected_sub f =
          match f () with
          | () -> assert_failure (label ^ ": checker accepted unsound program")
          | exception Checker.Rejected { refuted = true; msg; _ } ->
            assert_bool (label ^ ": expected substring " ^ expected_sub ^ " in:\n" ^ msg)
              (contains msg expected_sub)
          | exception Checker.Rejected { refuted = false; msg; _ } ->
            assert_failure (label ^ ": expected refuted, got undecided:\n" ^ msg) in
        let lc = dummy_loc in
        let lat_ab = match LatticeDefs.build_poset [["A"]; ["B"]] with
          | Ok p -> p | Error m -> assert_failure m in
        let lat_a = match LatticeDefs.build_poset [["A"]] with
          | Ok p -> p | Error m -> assert_failure m in
        let lat_abc = match LatticeDefs.build_poset [["A"; "B"]; ["C"]] with
          | Ok p -> p | Error m -> assert_failure m in
        let e = VNam (Lattice_sort, "e") in
        let f = VNam (Lattice_sort, "f") in
        let ctx item = { Checker.item; arm = None } in
        let lat_eq a b = A (Lattice_atom (LatticeDefs.Eq (a, b, lc))) in
        let lat_leq a b = A (Lattice_atom (LatticeDefs.Leq (a, b, lc))) in
        let meet_ab_bot =
          lat_eq (LatticeDefs.Meet (LatticeDefs.Const "A", LatticeDefs.Const "B"))
            LatticeDefs.Bot in

        (* T1. Free universal type variable, empty premises: takes the validity path. *)
        Checker.check_program (annotated {|
lattice A, B
let rec outer : ∀a. a → a = fun x ->
  let rec inner : ∀b[A /\ B = \bot]. b → b = fun y -> y in
  x
|});

        (* T2. Premise-bearing SatEx with ground lattice constraint. *)
        Checker.check_program (annotated {|
lattice A, B
datatype Cap : lattice
let rec outer : ∀e[e <= A]. Cap e → Cap e = fun x ->
  let rec inner : ∀b[A /\ B = \bot]. b → b = fun y -> y in
  x
|});

        (* T2b. Free lattice variable and surviving scheme binder, with and without premise. *)
        Checker.check_program (annotated {|
lattice A, B
datatype Cap : lattice
let rec outer : ∀e[e <= A]. Cap e → Cap e = fun x ->
  let rec inner : ∀f[f <= e && A /\ B = \bot]. Cap f → Cap f = fun y -> y in
  x
|});
        let free_var_no_prem =
          Checker.All ([e],
            Checker.SatEx ([f],
              Checker.Atoms [
                Checker.mk_leaf ~ctx:(ctx "free_var") ~kind:Checker.Inhabitation
                  ~what:"satisfiability of the type of inner"
                  (lat_leq (LatticeDefs.LVar f) (LatticeDefs.LVar e));
                Checker.mk_leaf ~ctx:(ctx "free_var") ~kind:Checker.Inhabitation
                  ~what:"satisfiability of the type of inner"
                  meet_ab_bot;
              ])) in
        Checker.check_items_by_lattice ["free_var", free_var_no_prem, lat_ab];

        (* T3. After Sub <= A, Sub <= B, both open shapes refute A /\ B = Bot. *)
        expect_refuted "T1 refuted after Sub <= A, Sub <= B"
          "satisfiability of the type of inner" (fun () ->
            Checker.check_program (annotated {|
lattice A, B
lattice Sub <= A, Sub <= B
let rec outer : ∀a. a → a = fun x ->
  let rec inner : ∀b[A /\ B = \bot]. b → b = fun y -> y in
  x
|}));
        expect_refuted "T2b refuted after Sub <= A, Sub <= B"
          "satisfiability of the type of inner" (fun () ->
            Checker.check_program (annotated {|
lattice A, B
lattice Sub <= A, Sub <= B
datatype Cap : lattice
let rec outer : ∀e[e <= A]. Cap e → Cap e = fun x ->
  let rec inner : ∀f[f <= e && A /\ B = \bot]. Cap f → Cap f = fun y -> y in
  x
|}));

        (* T4. Ground premise Top <= A stays universal (mutation control for binder placement). *)
        expect_refuted "ground premise Top <= A stays universal"
          "satisfiability of the type of inner" (fun () ->
            Checker.check_program (annotated {|
lattice A
let rec outer : ∀a[\top <= A]. a → a = fun x ->
  let rec inner : ∀b[A <= \bot]. b → b = fun y -> y in
  x
|}));

        (* T5. Up-set guard under the SatEx binder (mutation control: accepted if guard is omitted). *)
        let e_leq_ac =
          lat_leq (LatticeDefs.LVar e)
            (LatticeDefs.Meet (LatticeDefs.Const "A", LatticeDefs.Const "C")) in
        let b_meet_e_bot =
          lat_leq (LatticeDefs.Meet (LatticeDefs.Const "B", LatticeDefs.LVar e))
            LatticeDefs.Bot in
        let guard_ob =
          Checker.All ([e],
            Checker.Imp ([e_leq_ac],
              Checker.SatEx ([],
                Checker.Atoms [
                  Checker.mk_leaf ~ctx:(ctx "guarded") ~kind:Checker.Inhabitation
                    ~what:"satisfiability of the type of guarded" e_leq_ac;
                  Checker.mk_leaf ~ctx:(ctx "guarded") ~kind:Checker.Inhabitation
                    ~what:"satisfiability of the type of guarded" b_meet_e_bot;
                ]))) in
        expect_refuted "up-set guard under SatEx binder" "guarded" (fun () ->
            Checker.check_items_by_lattice ["guarded", guard_ob, lat_abc]);

        (* T5b. Diagnosis sub-queries thread the lattice poset, blaming only A <= Bot. *)
        let diag_ob =
          Checker.All ([e],
            Checker.Imp ([lat_leq (LatticeDefs.LVar e) (LatticeDefs.Const "A")],
              Checker.SatEx ([],
                Checker.Atoms [
                  Checker.mk_leaf ~ctx:(ctx "diag") ~kind:Checker.Inhabitation
                    ~what:"open-world meet conjunct" meet_ab_bot;
                  Checker.mk_leaf ~ctx:(ctx "diag") ~kind:Checker.Inhabitation
                    ~what:"impossible constant-below-bot conjunct"
                    (lat_leq (LatticeDefs.Const "A") LatticeDefs.Bot);
                ]))) in
        (match Checker.check_items_by_lattice ["diag", diag_ob, lat_ab] with
         | () -> assert_failure "diagnosis test must be refuted"
         | exception Checker.Rejected { refuted = true; msg; _ } ->
           assert_bool ("expected only impossible conjunct blamed, got:\n" ^ msg)
             (contains msg "impossible constant-below-bot conjunct"
              && not (contains msg "open-world meet conjunct"))
         | exception Checker.Rejected { refuted = false; msg; _ } ->
           assert_failure ("expected refuted in diagnosis test, got undecided:\n" ^ msg));

        (* T5d. Outer defining equalities over lattice constants must not be substituted into SatEx. *)
        let cap_hoistable =
          Checker.Ex ([e],
            Checker.Conj [
              Checker.Atoms [
                Checker.mk_leaf ~ctx:(ctx "capture_hoist") ~what:"outer equality"
                  (lat_eq (LatticeDefs.LVar e) (LatticeDefs.Const "A"));
              ];
              Checker.SatEx ([],
                Checker.Atoms [
                  Checker.mk_leaf ~ctx:(ctx "capture_hoist") ~kind:Checker.Inhabitation
                    ~what:"inner requires Top <= e"
                    (lat_leq LatticeDefs.Top (LatticeDefs.LVar e));
                ]);
            ]) in
        expect_refuted "outer equality e = A must not be captured by SatEx"
          "inner requires Top <= e" (fun () ->
            Checker.check_items_by_lattice ["capture_hoist", cap_hoistable, lat_a]);
        let cap_nonhoistable =
          Checker.Ex ([e; f],
            Checker.Conj [
              Checker.Atoms [
                Checker.mk_leaf ~ctx:(ctx "capture_nonhoist") ~what:"outer equality"
                  (lat_eq (LatticeDefs.LVar e)
                     (LatticeDefs.Meet (LatticeDefs.LVar f, LatticeDefs.Const "A")));
              ];
              Checker.SatEx ([],
                Checker.Atoms [
                  Checker.mk_leaf ~ctx:(ctx "capture_nonhoist") ~kind:Checker.Inhabitation
                    ~what:"inner requires Top <= e"
                    (lat_leq LatticeDefs.Top (LatticeDefs.LVar e));
                ]);
            ]) in
        expect_refuted "outer non-hoistable equality e = f /\\ A must not be captured by SatEx"
          "inner requires Top <= e" (fun () ->
            Checker.check_items_by_lattice ["capture_nonhoist", cap_nonhoistable, lat_a]);
        (* Trivial SatEx disappearing under simplification must not leave a
           redundant outer lattice existential for check_term_witnesses to reject. *)
        let g = VNam (Lattice_sort, "g") in
        let cap_trivial_satex =
          Checker.Ex ([e; f],
            Checker.Conj [
              Checker.Atoms [
                Checker.mk_leaf ~ctx:(ctx "capture_trivial") ~what:"outer equality"
                  (lat_eq (LatticeDefs.LVar e)
                     (LatticeDefs.Meet (LatticeDefs.LVar f, LatticeDefs.Const "A")));
              ];
              Checker.SatEx ([g],
                Checker.Atoms [
                  Checker.mk_leaf ~ctx:(ctx "capture_trivial") ~kind:Checker.Inhabitation
                    ~what:"trivial inner equality"
                    (lat_eq (LatticeDefs.LVar g) (LatticeDefs.LVar e));
                ]);
            ]) in
        Checker.check_items_by_lattice ["capture_trivial", cap_trivial_satex, lat_a];
        (* When a non-trivial inequality survives beside [g = e] inside SatEx,
           simplifying [sf] on the fallback must drop [g = e] so the capture
           guard sees [e] is no longer free. *)
        let lat_ab_ord = match LatticeDefs.build_poset [["A"; "B"]] with
          | Ok p -> p | Error m -> assert_failure m in
        let cap_fallback_satex =
          Checker.Ex ([e; f],
            Checker.Conj [
              Checker.Atoms [
                Checker.mk_leaf ~ctx:(ctx "capture_fallback") ~what:"outer equality"
                  (lat_eq (LatticeDefs.LVar e)
                     (LatticeDefs.Meet (LatticeDefs.LVar f, LatticeDefs.Const "A")));
              ];
              Checker.SatEx ([g],
                Checker.Atoms [
                  Checker.mk_leaf ~ctx:(ctx "capture_fallback") ~kind:Checker.Inhabitation
                    ~what:"inner equality"
                    (lat_eq (LatticeDefs.LVar g) (LatticeDefs.LVar e));
                  Checker.mk_leaf ~ctx:(ctx "capture_fallback") ~kind:Checker.Inhabitation
                    ~what:"independent inequality"
                    (lat_leq (LatticeDefs.Const "A") (LatticeDefs.Const "B"));
                ]);
            ]) in
        Checker.check_items_by_lattice ["capture_fallback", cap_fallback_satex, lat_ab_ord];
        (* Dependent outer equality that also discharges the whole SatEx under
           global coordinates must not lose its witness to the capture guard. *)
        let b = VNam (Type_sort, "b") in
        let bool_ty = TCons (booltype, []) in
        let id_fun = Lam (None, [(PVar ("y", lc), [], Var ("y", lc))], lc) in
        let call_id_x = App (Var ("id", lc), Var ("x", lc), lc) in
        let mk_lat_outer decls inner =
          mk_outer_letrec ~loc:lc ~decls:[ILatticeDecl (None, decls, lc)]
            "outer" ([], [], Fun (bool_ty, bool_ty))
            (Lam (None, [(PVar ("x", lc), [], inner)], lc)) in
        let id_sch =
          ([b],
           [lat_eq (LatticeDefs.LVar e)
              (LatticeDefs.Meet (LatticeDefs.LVar f, LatticeDefs.Const "A"))],
           Fun (TVar b, TVar b)) in
        let dep_eq_prog =
          mk_lat_outer [["A"]]
            (mk_inferred_letrec ~loc:lc ~has_free:true "id" id_sch id_fun call_id_x) in
        Checker.check_program dep_eq_prog;
        (* Same dependent outer equality when an independent inequality survives
           inside SatEx (reflexive [A <= A] or declared [A <= B]). *)
        let dep_eq_with_ineq decls extra_atom =
          let sch =
            ([b],
             [lat_eq (LatticeDefs.LVar e)
                (LatticeDefs.Meet (LatticeDefs.LVar f, LatticeDefs.Const "A"));
              extra_atom],
             Fun (TVar b, TVar b)) in
          mk_lat_outer decls
            (mk_inferred_letrec ~loc:lc ~has_free:true "id" sch id_fun call_id_x) in
        Checker.check_program
          (dep_eq_with_ineq [["A"]] (lat_leq (LatticeDefs.Const "A") (LatticeDefs.Const "A")));
        Checker.check_program
          (dep_eq_with_ineq [["A"; "B"]] (lat_leq (LatticeDefs.Const "A") (LatticeDefs.Const "B")));
        (* Hoistable outer equality beside an open-world SatEx conjunct still
           keeps the SatEx existential coordinates via hoisting. *)
        let hoist_open_world =
          Checker.Ex ([e],
            Checker.Conj [
              Checker.Atoms [
                Checker.mk_leaf ~ctx:(ctx "hoist_open") ~what:"outer equality"
                  (lat_eq (LatticeDefs.LVar e) (LatticeDefs.Const "A"));
              ];
              Checker.SatEx ([],
                Checker.Atoms [
                  Checker.mk_leaf ~ctx:(ctx "hoist_open") ~kind:Checker.Inhabitation
                    ~what:"inner equality"
                    (lat_eq (LatticeDefs.LVar e) (LatticeDefs.Const "A"));
                  Checker.mk_leaf ~ctx:(ctx "hoist_open") ~kind:Checker.Inhabitation
                    ~what:"open-world meet" meet_ab_bot;
                ]);
            ]) in
        Checker.check_items_by_lattice ["hoist_open", hoist_open_world, lat_ab];
        (* Soundness control: with e = A (no f), e = A /\ A /\ h <= Bot is
           refuted directly; with e = f /\ A, it fails for f = Top so
           check_term_witnesses rejects the unwitnessed f. *)
        let h = VNam (Lattice_sort, "h") in
        let lat_ac = match LatticeDefs.build_poset [["A"]; ["C"]] with
          | Ok p -> p | Error m -> assert_failure m in
        let strengthen_soundness_ground =
          Checker.All ([h],
            Checker.Imp ([lat_leq (LatticeDefs.LVar h)
                            (LatticeDefs.Meet (LatticeDefs.Const "A", LatticeDefs.Const "C"))],
              Checker.Ex ([e],
                Checker.Conj [
                  Checker.Atoms [
                    Checker.mk_leaf ~ctx:(ctx "strengthen_sound_g") ~what:"outer equality"
                      (lat_eq (LatticeDefs.LVar e) (LatticeDefs.Const "A"));
                  ];
                  Checker.SatEx ([],
                    Checker.Atoms [
                      Checker.mk_leaf ~ctx:(ctx "strengthen_sound_g") ~kind:Checker.Inhabitation
                        ~what:"inner equality"
                        (lat_eq (LatticeDefs.LVar e) (LatticeDefs.Const "A"));
                      Checker.mk_leaf ~ctx:(ctx "strengthen_sound_g") ~kind:Checker.Inhabitation
                        ~what:"contradicts global A"
                        (lat_leq (LatticeDefs.Meet (LatticeDefs.Const "A", LatticeDefs.LVar h))
                           LatticeDefs.Bot);
                    ]);
                ]))) in
        expect_refuted "aliased outer A refutes conjunct contradicting global A"
          "contradicts global A" (fun () ->
            Checker.check_items_by_lattice ["strengthen_sound_g", strengthen_soundness_ground, lat_ac]);
        let strengthen_soundness =
          Checker.All ([h],
            Checker.Imp ([lat_leq (LatticeDefs.LVar h)
                            (LatticeDefs.Meet (LatticeDefs.Const "A", LatticeDefs.Const "C"))],
              Checker.Ex ([e; f],
                Checker.Conj [
                  Checker.Atoms [
                    Checker.mk_leaf ~ctx:(ctx "strengthen_sound") ~what:"outer equality"
                      (lat_eq (LatticeDefs.LVar e)
                         (LatticeDefs.Meet (LatticeDefs.LVar f, LatticeDefs.Const "A")));
                  ];
                  Checker.SatEx ([],
                    Checker.Atoms [
                      Checker.mk_leaf ~ctx:(ctx "strengthen_sound") ~kind:Checker.Inhabitation
                        ~what:"inner equality"
                        (lat_eq (LatticeDefs.LVar e)
                           (LatticeDefs.Meet (LatticeDefs.LVar f, LatticeDefs.Const "A")));
                      Checker.mk_leaf ~ctx:(ctx "strengthen_sound") ~kind:Checker.Inhabitation
                        ~what:"contradicts global A"
                        (lat_leq (LatticeDefs.Meet (LatticeDefs.Const "A", LatticeDefs.LVar h))
                           LatticeDefs.Bot);
                    ]);
                ]))) in
        expect_refuted "unwitnessed f failing at f = Top is rejected by term-witness check"
          "lattice existential requires a term witness" (fun () ->
            Checker.check_items_by_lattice ["strengthen_sound", strengthen_soundness, lat_ac]);
        (* Non-hoistable outer equality beside an open-world SatEx conjunct (A /\ B = Bot)
           aliases only the outer definition and leaves A and B existential: accepted before Sub, refuted after. *)
        let lat_ab_sub = match LatticeDefs.build_poset [["Sub"; "A"]; ["Sub"; "B"]] with
          | Ok p -> p | Error m -> assert_failure m in
        let nonhoist_open_world =
          Checker.Ex ([e; f],
            Checker.Conj [
              Checker.Atoms [
                Checker.mk_leaf ~ctx:(ctx "nonhoist_open") ~what:"outer equality"
                  (lat_eq (LatticeDefs.LVar e)
                     (LatticeDefs.Meet (LatticeDefs.LVar f, LatticeDefs.Const "A")));
              ];
              Checker.SatEx ([],
                Checker.Atoms [
                  Checker.mk_leaf ~ctx:(ctx "nonhoist_open") ~kind:Checker.Inhabitation
                    ~what:"inner equality"
                    (lat_eq (LatticeDefs.LVar e)
                       (LatticeDefs.Meet (LatticeDefs.LVar f, LatticeDefs.Const "A")));
                  Checker.mk_leaf ~ctx:(ctx "nonhoist_open") ~kind:Checker.Inhabitation
                    ~what:"open-world meet" meet_ab_bot;
                ]);
            ]) in
        Checker.check_items_by_lattice ["nonhoist_open", nonhoist_open_world, lat_ab];
        expect_refuted "non-hoistable open-world meet refuted after Sub <= A, Sub <= B"
          "open-world meet" (fun () ->
            Checker.check_items_by_lattice ["nonhoist_open", nonhoist_open_world, lat_ab_sub]);
        (* Surviving SatEx lattice binder g stays inside SatEx when pinning A. *)
        let nonhoist_surviving_binder =
          Checker.Ex ([e; f],
            Checker.Conj [
              Checker.Atoms [
                Checker.mk_leaf ~ctx:(ctx "nonhoist_binder") ~what:"outer equality"
                  (lat_eq (LatticeDefs.LVar e)
                     (LatticeDefs.Meet (LatticeDefs.LVar f, LatticeDefs.Const "A")));
              ];
              Checker.SatEx ([g],
                Checker.Atoms [
                  Checker.mk_leaf ~ctx:(ctx "nonhoist_binder") ~kind:Checker.Inhabitation
                    ~what:"inner binder bound"
                    (lat_leq (LatticeDefs.LVar g) (LatticeDefs.Const "B"));
                  Checker.mk_leaf ~ctx:(ctx "nonhoist_binder") ~kind:Checker.Inhabitation
                    ~what:"inner equality"
                    (lat_eq (LatticeDefs.LVar e)
                       (LatticeDefs.Meet (LatticeDefs.LVar f, LatticeDefs.Const "A")));
                  Checker.mk_leaf ~ctx:(ctx "nonhoist_binder") ~kind:Checker.Inhabitation
                    ~what:"open-world meet" meet_ab_bot;
                ]);
            ]) in
        Checker.check_items_by_lattice ["nonhoist_binder", nonhoist_surviving_binder, lat_ab];
        (* Monotonicity soundness with pinned A under A <= B, C: pinning A via v_A = A
           still enforces |LC_cex_A| => |LC_cex_B| inside SatEx. *)
        let pinned_monotone_sound =
          Checker.All ([h],
            Checker.Imp ([lat_leq (LatticeDefs.LVar h)
                            (LatticeDefs.Meet (LatticeDefs.Const "A", LatticeDefs.Const "C"))],
              Checker.Ex ([e; f],
                Checker.Conj [
                  Checker.Atoms [
                    Checker.mk_leaf ~ctx:(ctx "pinned_monotone") ~what:"outer equality"
                      (lat_eq (LatticeDefs.LVar e)
                         (LatticeDefs.Meet (LatticeDefs.LVar f, LatticeDefs.Const "A")));
                  ];
                  Checker.SatEx ([],
                    Checker.Atoms [
                      Checker.mk_leaf ~ctx:(ctx "pinned_monotone") ~kind:Checker.Inhabitation
                        ~what:"inner equality"
                        (lat_eq (LatticeDefs.LVar e)
                           (LatticeDefs.Meet (LatticeDefs.LVar f, LatticeDefs.Const "A")));
                      Checker.mk_leaf ~ctx:(ctx "pinned_monotone") ~kind:Checker.Inhabitation
                        ~what:"h below A meet C"
                        (lat_leq (LatticeDefs.LVar h)
                           (LatticeDefs.Meet (LatticeDefs.Const "A", LatticeDefs.Const "C")));
                      Checker.mk_leaf ~ctx:(ctx "pinned_monotone") ~kind:Checker.Inhabitation
                        ~what:"B disjoint from h"
                        (lat_leq (LatticeDefs.Meet (LatticeDefs.Const "B", LatticeDefs.LVar h))
                           LatticeDefs.Bot);
                    ]);
                ]))) in
        expect_refuted "pinned A preserves A <= B monotonicity under SatEx"
          "pinned_monotone" (fun () ->
            Checker.check_items_by_lattice ["pinned_monotone", pinned_monotone_sound, lat_abc]);
        (* Outer-constant aliasing without pinning inner atoms: substituting
           e = f /\ (A /\ B) and g = f /\ (A /\ B) discharges e = g in probe's
           SatEx for every f, leaving P's own existential coordinates unpinned
           both when P mentions A, B and when P mentions C, D with A <= C, B <= D. *)
        let probe_prog decls p_atom =
          let rhs_ab =
            LatticeDefs.Meet (LatticeDefs.LVar f,
              LatticeDefs.Meet (LatticeDefs.Const "A", LatticeDefs.Const "B")) in
          let id_two_sch =
            ([b],
             [lat_eq (LatticeDefs.LVar e) rhs_ab;
              lat_eq (LatticeDefs.LVar g) rhs_ab],
             Fun (TVar b, TVar b)) in
          let probe_sch =
            ([b],
             [lat_eq (LatticeDefs.LVar e) (LatticeDefs.LVar g); p_atom],
             Fun (TVar b, TVar b)) in
          mk_lat_outer decls
            (mk_inferred_letrec ~loc:lc ~has_free:true "id" id_two_sch id_fun
               (mk_inferred_letrec ~loc:lc ~has_free:true "probe" probe_sch id_fun call_id_x)) in
        Checker.check_program (probe_prog [["A"]; ["B"]] meet_ab_bot);
        Checker.check_program
          (probe_prog [["A"; "C"]; ["B"; "D"]]
             (lat_eq (LatticeDefs.Meet (LatticeDefs.Const "C", LatticeDefs.Const "D"))
                LatticeDefs.Bot));
        (* Confirm round 3 cases: exact aliased residual holds for arbitrary f
           with inner coordinates staying existential (no pinning of A or B):
           1. e = f /\ (A \/ B) beside A /\ B = Bot (inner takes A' = A \/ B, B' = false);
           2. e = f /\ A and g = B beside g <= Top and A /\ B = Bot (inner takes A' = A, B' = false). *)
        let probe_ab_prog id_reqs probe_reqs =
          let id_sch' = ([b], id_reqs, Fun (TVar b, TVar b)) in
          let probe_sch' = ([b], probe_reqs, Fun (TVar b, TVar b)) in
          mk_lat_outer [["A"]; ["B"]]
            (mk_inferred_letrec ~loc:lc ~has_free:true "id" id_sch' id_fun
               (mk_inferred_letrec ~loc:lc ~has_free:true "probe" probe_sch' id_fun call_id_x)) in
        let join_eq =
          lat_eq (LatticeDefs.LVar e)
            (LatticeDefs.Meet (LatticeDefs.LVar f,
               LatticeDefs.Join (LatticeDefs.Const "A", LatticeDefs.Const "B"))) in
        Checker.check_program (probe_ab_prog [join_eq] [join_eq; meet_ab_bot]);
        let eq_fa =
          lat_eq (LatticeDefs.LVar e)
            (LatticeDefs.Meet (LatticeDefs.LVar f, LatticeDefs.Const "A")) in
        let eq_gb = lat_eq (LatticeDefs.LVar g) (LatticeDefs.Const "B") in
        let g_leq_top = lat_leq (LatticeDefs.LVar g) LatticeDefs.Top in
        Checker.check_program
          (probe_ab_prog [eq_fa; eq_gb] [eq_fa; g_leq_top; meet_ab_bot]);
        (* Order and lattice existentials in one Ex must be checked together so
           neither sort can serve as an unwitnessed escape hatch for the other,
           and a joint failure reports both sorts rather than blaming order alone. *)
        expect_refuted "mixed order and lattice existential with no simultaneous term witness"
          "order and lattice existentials require simultaneous term witnesses" (fun () ->
            Checker.check_program (annotated {|
datatype Gate : order * order * lattice * lattice
datacons Same : ∀o,p,e,f[o = p && e = f]. Gate (o,p,e,f)
datatype Out : order * lattice
datacons Pack : ∀o,p,e,f. (Gate (o,p,e,f) → Bool) ⟶ Out (o,e)
let rec bad : ∀o,e. Bool → Out (o,e) =
  fun _ -> Pack (function Same -> assert false)
|}));
        expect_refuted "mixed order and lattice existential where only lattice lacks a witness"
          "order and lattice existentials require simultaneous term witnesses" (fun () ->
            Checker.check_program (annotated {|
datatype Gate : order * order * lattice * lattice
datacons Same : ∀o,p,e,f[p <= p && e = f]. Gate (o,p,e,f)
datatype Out : order * lattice
datacons Pack : ∀o,p,e,f. (Gate (o,p,e,f) → Bool) ⟶ Out (o,e)
let rec bad : ∀o,e. Bool → Out (o,e) =
  fun _ -> Pack (function Same -> assert false)
|}));

        (* T7. Checker accepts open-shape SatEx with free lattice variable (note 2 via annotated). *)
        Checker.check_program (annotated {|
lattice A, B
datatype Cap : lattice
let rec outer : ∀e[e <= A]. Cap e → Cap e = fun x ->
  let rec inner : ∀f[f <= e]. Cap f → Cap f = fun y -> y in
  x
|}));
    "#474: smt_query emits explicit existential lattice coordinate binders only on lattice SatEx" >:: (fun () ->
        let lc = dummy_loc in
        let lat_ab = match LatticeDefs.build_poset [["A"; "B"]] with
          | Ok p -> p | Error m -> assert_failure m in
        let e = VNam (Lattice_sort, "e") in
        let f = VNam (Lattice_sort, "f") in
        let lat_eq a b = A (Lattice_atom (LatticeDefs.Eq (a, b, lc))) in
        let lat_leq a b = A (Lattice_atom (LatticeDefs.Leq (a, b, lc))) in
        let meet_bot =
          Checker.mk_leaf
            (lat_eq (LatticeDefs.Meet (LatticeDefs.Const "A", LatticeDefs.Const "B"))
               LatticeDefs.Bot) in
        let satex_smt =
          Checker.smt_query ~lattice:lat_ab (Checker.SatEx ([], Checker.Atoms [meet_bot])) in
        assert_bool ("expected existential coordinate binder in:\n" ^ satex_smt)
          (contains satex_smt "(exists ((|LC_cex_A| Bool) (|LC_cex_B| Bool))");
        assert_bool ("expected up-set monotonicity guard in:\n" ^ satex_smt)
          (contains satex_smt "(=> |LC_cex_A| |LC_cex_B|)");
        assert_bool ("expected local let aliases in:\n" ^ satex_smt)
          (contains satex_smt "(let ((|LC_A| (|LC_fn_A| |LC_cex_A|)) (|LC_B| (|LC_fn_B| |LC_cex_B|)))");
        let ex_smt =
          Checker.smt_query ~lattice:lat_ab (Checker.Ex ([], Checker.Atoms [meet_bot])) in
        assert_bool ("Ex must keep global |LC_A| without coordinate binder:\n" ^ ex_smt)
          (contains ex_smt "|LC_A|" && not (contains ex_smt "|LC_cex_") && not (contains ex_smt "(let ("));
        let no_const_smt =
          Checker.smt_query ~lattice:lat_ab
            (Checker.SatEx ([f],
               Checker.Atoms [Checker.mk_leaf (lat_leq (LatticeDefs.LVar f) (LatticeDefs.LVar e))])) in
        assert_bool ("SatEx without lattice constants must not bind coordinates:\n" ^ no_const_smt)
          (not (contains no_const_smt "|LC_cex_") && not (contains no_const_smt "(let ("));
        let imp_smt =
          Checker.smt_query ~lattice:lat_ab
            (Checker.Imp ([lat_leq LatticeDefs.Top (LatticeDefs.Const "A")],
               Checker.SatEx ([], Checker.Atoms [meet_bot]))) in
        let expected_prefix = "(=> (lleq L_Top |LC_A|) (exists ((|LC_cex_A| Bool)" in
        assert_bool ("premise must stay outside SatEx coordinate binder:\n" ^ imp_smt)
          (String.starts_with ~prefix:expected_prefix imp_smt));
    "#489: Smt.mentions_lattice_constant detects lattice constants in checker and Horn printing only" >:: (fun () ->
        let lc = dummy_loc in
        let const_atom =
          A (Lattice_atom (LatticeDefs.Leq (LatticeDefs.Const "A", LatticeDefs.Top, lc))) in
        let var_atom =
          A (Lattice_atom (LatticeDefs.Leq (
               LatticeDefs.Bot, LatticeDefs.LVar (VNam (Lattice_sort, "LC_A")), lc))) in
        let ord_atom =
          A (Order_atom (OrderDefs.Leq (OrderDefs.Const "LC_A", OrderDefs.Top, lc))) in
        let typ_atom =
          Eqty (TCons (CNam "LC_A", []), TCons (booltype, []), lc) in
        assert_bool "checker-mode lattice constant"
          (Smt.mentions_lattice_constant (Smt.atom const_atom));
        assert_bool "Horn-mode lattice constant"
          (Smt.with_horn_lattice (fun () ->
               Smt.mentions_lattice_constant (Smt.atom const_atom)));
        assert_bool "lattice variable named LC_A is not a constant"
          (not (Smt.mentions_lattice_constant (Smt.atom var_atom)));
        assert_bool "order constant named LC_A is not a lattice constant"
          (not (Smt.mentions_lattice_constant (Smt.atom ord_atom)));
        assert_bool "type constructor named LC_A is not a lattice constant"
          (not (Smt.mentions_lattice_constant (Smt.atom typ_atom))));
    "describe dispatches on leaf.kind rather than leaf.what prose" >:: (fun () ->
        let ctx = { Checker.item = "the definition of f"; arm = None } in
        let af_leaf =
          Checker.mk_leaf ~ctx ~kind:Checker.Assert_false ~what:"custom prose" (CFalse dummy_loc) in
        let other_leaf =
          Checker.mk_leaf ~ctx ~what:"assert false" (CFalse dummy_loc) in
        assert_equal ~printer:Fun.id
          "the branch ending in assert false, in the definition of f"
          (Checker.describe ~blamed:false af_leaf);
        assert_equal ~printer:Fun.id
          "the branch ending in assert false is reachable: its premises do not \
           contradict each other under the inferred types, in the definition of f"
          (Checker.describe ~decided:true ~blamed:true af_leaf);
        assert_equal ~printer:Fun.id
          "the branch ending in assert false may be reachable: the solver could \
           not show that its premises contradict each other, in the definition of f"
          (Checker.describe ~decided:false ~blamed:true af_leaf);
        assert_equal ~printer:Fun.id
          "FALSE (assert false), in the definition of f"
          (Checker.describe ~blamed:false other_leaf);
        assert_equal ~printer:Fun.id
          "FALSE does not follow (assert false), in the definition of f"
          (Checker.describe ~decided:true ~blamed:true other_leaf);
        assert_equal ~printer:Fun.id
          "FALSE does not follow (assert false), in the definition of f"
          (Checker.describe ~decided:false ~blamed:true other_leaf);
        (* Backing out an overflowing binding preserves the originating leaf's kind. *)
        let k = num_v "x" and m = num_v "y" in
        let big = 1099511627777 and den = 1099511627776 in
        let eq_leaf =
          Checker.mk_leaf ~ctx ~kind:Checker.Bound_scheme ~what:"requirement"
            (A (Num_atom (NumDefs.Eq (NumDefs.Lin (1, 1, k),
                                      NumDefs.Lin (big, den, m), dummy_loc)))) in
        let bound_leaf =
          Checker.mk_leaf ~ctx ~what:"bound"
            (A (Num_atom (NumDefs.Leq (NumDefs.Lin (big, den, k),
                                       NumDefs.Cst (1, 1), dummy_loc)))) in
        let _, _, restored = Checker.one_point (vars_of_list [k]) [eq_leaf; bound_leaf] in
        assert_bool "backed-out defining equation keeps Bound_scheme kind"
          (List.exists (fun l -> l.Checker.kind = Checker.Bound_scheme) restored));
    "#317: local let rec call witnesses and Checker.gen / solved_index_witnesses parity" >:: (fun () ->
        let with_uses uses items =
          List.map (function
              | ILetRecVal (d, x, e, s, t, ch, p, l) ->
                ILetRecVal (d, x, e, s, t, {ch with uses}, p, l)
              | ILetVal (d, pat, e, s, ss, ch, p, l) ->
                ILetVal (d, pat, e, s, ss, {ch with uses}, p, l)
              | item -> item) items in
        let expect_refuted label substr items =
          match Checker.check_program items with
          | () -> assert_failure ("checker accepted " ^ label)
          | exception Checker.Rejected { refuted = true; msg; _ } ->
            assert_bool (label ^ ": expected '" ^ substr ^ "' in:\n" ^ msg)
              (contains msg substr)
          | exception Checker.Rejected { refuted = false; msg; _ } ->
            assert_failure (label ^ " was undecided:\n" ^ msg) in
        let o = VNam (Order_sort, "o") and p = VNam (Order_sort, "p")
        and q = VNam (Order_sort, "q") and n = num_v "n" and m = num_v "m"
        and u = num_v "u" in
        (* 1. Direct Checker.gen checks on local let rec call witnesses:
              valid witnesses pass quantifier-free; wrong ones are refuted;
              out-of-scope or non-scheme variables are rejected as malformed. *)
        let ord_param_items = annotated {|
order Low ≤ High
datatype Level : order
external let make_lvl : ∀o[Low ≤ o]. Bool → Level o = "fun _ -> assert false"
let rec f : Bool → Bool = fun _ ->
  let rec h : ∀o[Low ≤ o]. Bool → Level o = fun b -> make_lvl b in
  let _ = h True in True
|} in
        let h_loc = single_use_loc "h" ord_param_items in
        let good_ord = with_uses
            [("h", h_loc), ([{wvar = o; wdef = WEq (Alien (Order_term (OrderDefs.Const "Low")))}], [])]
            ord_param_items in
        (match counted good_ord with
         | None, 0 -> ()
         | None, qn -> assert_failure (Printf.sprintf "expected 0 quantifiers, got %d" qn)
         | Some (_, msg), _ -> assert_failure ("expected accepted:\n" ^ msg));
        let wrong_ord = with_uses
            [("h", h_loc), ([{wvar = o; wdef = WEq (Alien (Order_term OrderDefs.Bot))}], [])]
            ord_param_items in
        expect_refuted "wrong local let rec order witness" "requirement of h" wrong_ord;
        let bad_wvar = with_uses
            [("h", h_loc), ([{wvar = q; wdef = WEq (Alien (Order_term (OrderDefs.Const "Low")))}], [])]
            ord_param_items in
        expect_refuted "non-scheme wvar in local let rec witness"
          "witness for h is malformed" bad_wvar;
        let leaked_scope = with_uses
            [("h", h_loc), ([{wvar = o; wdef = WEq (TVar q)}], [(q, WScope o)])]
            ord_param_items in
        expect_refuted "WScope referencing local let rec's own vs in e2"
          "witness for h is malformed" leaked_scope;
        (* Numeric call witness on a local let rec also resolves against annotated vs:
           the witness eliminates the call's existential quantifier while leaving only
           [h]'s own inhabitation obligation under [∀n]. *)
        let num_local_items = annotated {|
let rec f : ∀n[0 ≤ n]. Integer n → Bool = fun x ->
  let rec h : ∀n, m[0 ≤ m ∧ m ≤ n]. Integer n → Bool = fun _ -> True in
  h x
|} in
        let h_num_loc = single_use_loc "h" num_local_items in
        let good_num = with_uses
            [("h", h_num_loc), ([{wvar = m; wdef = WEq (TVar u)}], [(u, WScope n)])]
            num_local_items in
        let without_v, q_without = counted num_local_items in
        assert_equal None without_v;
        (match counted good_num with
         | None, q_with ->
           assert_equal ~msg:"witness must eliminate the call quantifier"
             ~printer:string_of_int (q_without - 1) q_with
         | Some (_, msg), _ -> assert_failure ("expected numeric local witness accepted:\n" ^ msg));

        (* 2. Direct parity test between Infer.solved_index_witnesses and Checker.gen:
              verify the unwitnessed item is rejected for lacking a term witness, then
              run solved_index_witnesses on the exact annotated items Checker.gen checks,
              attach the emitted uses, and assert Checker accepts them. *)
        let check_parity ~label ~expect_h items =
          expect_refuted (label ^ " (unwitnessed control)")
            "existential requires a term witness" items;
          let items', uses = attach_solved_index_witnesses items in
          let h_count = List.length (List.filter (fun ((k, _), _) -> k = "h") uses) in
          assert_equal ~msg:(label ^ ": witness count for h")
            ~printer:string_of_int expect_h h_count;
          match Checker.check_program items' with
          | () -> ()
          | exception Checker.Rejected { msg; _ } ->
            assert_failure (Printf.sprintf "%s: Checker rejected:\n%s" label msg) in
        check_parity ~label:"order param in e2" ~expect_h:1 ord_param_items;
        check_parity ~label:"order hidden in e2" ~expect_h:1 (annotated {|
order Low ≤ High
datatype Level : order
datacons LHigh : Level High
let rec f : Bool → Bool = fun _ ->
  let rec h : ∀o, p[Low ≤ p ∧ p ≤ o]. Level o → Bool = fun _ -> True in
  h LHigh
|});
        check_parity ~label:"lattice enclosing WScope in e2" ~expect_h:1 (annotated {|
lattice A ≤ Top, B ≤ Top
datatype Cap : lattice
let rec f : ∀e[A ≤ e]. Cap e → Bool = fun x ->
  let rec h : ∀f[e ≤ f ∧ B ≤ f]. Cap e → Bool = fun _ -> True in
  h x
|});
        check_parity ~label:"shadowed order variable across e1 and e2" ~expect_h:2 (annotated {|
order Low ≤ Mid ≤ High
datatype Level : order
let rec f : ∀o[Mid ≤ o]. Level o → Bool = fun a ->
  let rec h : ∀o, p[Low ≤ o ∧ o ≤ p ∧ p ≤ o]. Bool → Level o → Bool =
    fun flag x -> if flag then h False x else True in
  h True a
|});
        (* Unquantified free variable [q] in local [let rec] scheme: enters [outer] /
           [witnesses] and [ren_e2] via [Terms.letrec_bind] in both passes. *)
        let outer_decls = annotated {|
order Low ≤ High
datatype Level : order
|} in
        let lc1 = { dummy_loc with beg_pos = { dummy_loc.beg_pos with pos_lnum = 10 } } in
        let level v = TCons (CNam "Level", [TVar v]) in
        let bool_typ = TCons (booltype, []) in
        let ord_leq a b = A (Order_atom (OrderDefs.Leq (OrderDefs.OVar a, OrderDefs.OVar b, dummy_loc))) in
        let outer_item =
          ILetRecVal (None, "f",
                      Lam (None,
                           [PVar ("a", dummy_loc), [],
                            Letrec (None,
                                    (([p], [ord_leq q p; ord_leq p q], Fun (level q, bool_typ)),
                                     true, Inferred),
                                    "h",
                                    Lam (None, [One dummy_loc, [], Cons (CNam "True", [], dummy_loc)], dummy_loc),
                                    App (Var ("h", lc1), Var ("a", dummy_loc), dummy_loc),
                                    dummy_loc)],
                           dummy_loc),
                      ([o], [A (Order_atom (OrderDefs.Leq (OrderDefs.Const "Low", OrderDefs.OVar o, dummy_loc)))],
                       Fun (level o, bool_typ)),
                      [], no_choices, Written, dummy_loc) in
        check_parity ~label:"local let rec outer free witness variable" ~expect_h:1
          (outer_decls @ [outer_item]);
        let outer_witnessed, _ = attach_solved_index_witnesses (outer_decls @ [outer_item]) in
        let outer_defs = List.concat_map (function
            | ILetRecVal (_, "f", _, _, _, ch, _, _) -> ch.definitions
            | _ -> []) outer_witnessed in
        assert_equal ~msg:"local let rec outer free witness emits a definition witness"
          ~printer:string_of_int 1
          (List.length (List.filter (fun ((k, _), _) -> k = "h") outer_defs)));
    "#656: local binding order and lattice term witnesses" >:: (fun () ->
        let open Terms in
        let expect_refuted label substr items =
          match Checker.check_program items with
          | () -> assert_failure ("checker accepted " ^ label)
          | exception Checker.Rejected { refuted = true; msg; _ } ->
            assert_bool (label ^ ": expected '" ^ substr ^ "' in:\n" ^ msg)
              (contains msg substr)
          | exception Checker.Rejected { refuted = false; msg; _ } ->
            assert_failure (label ^ " was undecided:\n" ^ msg) in
        let with_defs definitions items =
          List.map (function
              | ILetRecVal (d, x, e, s, tests, ch, p, l) ->
                ILetRecVal (d, x, e, s, tests, {ch with definitions}, p, l)
              | ILetVal (d, pat, e, s, ss, ch, p, l) ->
                ILetVal (d, pat, e, s, ss, {ch with definitions}, p, l)
              | item -> item) items in
        let strip_uses items =
          List.map (function
              | ILetRecVal (d, x, e, s, tests, ch, p, l) ->
                ILetRecVal (d, x, e, s, tests, {ch with uses = []}, p, l)
              | ILetVal (d, pat, e, s, ss, ch, p, l) ->
                ILetVal (d, pat, e, s, ss, {ch with uses = []}, p, l)
              | item -> item) items in
        let defs_of items =
          List.concat_map (function
              | ILetRecVal (_, _, _, _, _, ch, _, _)
              | ILetVal (_, _, _, _, _, ch, _, _) -> ch.definitions
              | _ -> []) items in
        let e_v = VNam (Lattice_sort, "e") and f_v = VNam (Lattice_sort, "f")
        and g_v = VNam (Lattice_sort, "g") and h_v = VNam (Lattice_sort, "h")
        and o_v = VNam (Order_sort, "o") and p_v = VNam (Order_sort, "p")
        and n_v = num_v "n" in
        let loc_h = { dummy_loc with beg_pos = { dummy_loc.beg_pos with pos_lnum = 20 } } in
        let loc_c1 = { dummy_loc with beg_pos = { dummy_loc.beg_pos with pos_lnum = 21 } } in
        let loc_c2 = { dummy_loc with beg_pos = { dummy_loc.beg_pos with pos_lnum = 22 } } in
        let lat_leq a b = A (Lattice_atom (LatticeDefs.Leq (a, b, dummy_loc))) in
        let cap t = TCons (CNam "Cap", [t]) in
        let bool_typ = TCons (booltype, []) in
        (* 1. Direct Checker.local_witnesses validation and soundness on the
              outer_join shape: valid Bot, valid declared constant crossing SatEx,
              valid WScope, wrong witness, and malformed witnesses. *)
        let lat_decls = annotated {|
lattice A ≤ Top, B ≤ Top
datatype Cap : lattice
datacons CTop : Cap Top
external let make_cap_le_a : ∀e[e ≤ A]. Bool → Cap e = "fun _ -> CTop"
external let make_cap_b : ∀e[B ≤ e]. Bool → Cap e = "fun _ -> CTop"
|} in
        let mk_outer_join_item outer_phi =
          let h_sch =
            [f_v],
            [lat_leq (LatticeDefs.LVar e_v) (LatticeDefs.LVar f_v);
             lat_leq (LatticeDefs.Const "B") (LatticeDefs.LVar f_v)],
            Fun (cap (TVar e_v), cap (TVar f_v)) in
          let h_body =
            Lam (None, [One dummy_loc, [],
                        App (Var ("make_cap_b", loc_c1),
                             Cons (CNam "True", [], dummy_loc), dummy_loc)], dummy_loc) in
          let call_e2 =
            App (Var ("h", loc_c2),
                 App (Var ("make_cap_le_a", loc_c1),
                      Cons (CNam "True", [], dummy_loc), dummy_loc), dummy_loc) in
          let body =
            Lam (None, [One dummy_loc, [],
                        Letrec (None, (h_sch, true, Inferred), "h", h_body, call_e2, loc_h)],
                 dummy_loc) in
          ILetRecVal (None, "outer_join", body,
                      ([g_v], outer_phi, Fun (cap (TVar g_v), cap (Alien (Lattice_term LatticeDefs.Top)))),
                      [], no_choices, Written, dummy_loc) in
        let oj_items = lat_decls @ [mk_outer_join_item []] in
        expect_refuted "unwitnessed outer_join"
          "lattice existential requires a term witness" oj_items;
        (* Valid Bot witness passes. *)
        Checker.check_program (with_defs
            [("h", loc_h), ([{wvar = e_v; wdef = WEq (Alien (Lattice_term LatticeDefs.Bot))}], [])]
            oj_items);
        (* Valid declared constant A crossing inhabited's SatEx passes. *)
        Checker.check_program (with_defs
            [("h", loc_h), ([{wvar = e_v; wdef = WEq (Alien (Lattice_term (LatticeDefs.Const "A")))}], [])]
            oj_items);
        (* Valid WScope witness when outer g ≤ A passes. *)
        let oj_bounded = lat_decls @ [mk_outer_join_item [lat_leq (LatticeDefs.LVar g_v) (LatticeDefs.Const "A")]] in
        Checker.check_program (with_defs
            [("h", loc_h), ([{wvar = e_v; wdef = WEq (TVar h_v)}], [(h_v, WScope g_v)])]
            oj_bounded);
        (* Wrong witness e = Top is refuted by make_cap_le_a's requirement. *)
        expect_refuted "wrong local witness e = Top" "requirement of make_cap_le_a"
          (with_defs
             [("h", loc_h), ([{wvar = e_v; wdef = WEq (Alien (Lattice_term LatticeDefs.Top))}], [])]
             oj_items);
        (* Malformed local witnesses are rejected loudly. *)
        expect_refuted "local witness targeting own vs"
          "witness for local h is malformed"
          (with_defs
             [("h", loc_h), ([{wvar = f_v; wdef = WEq (Alien (Lattice_term LatticeDefs.Bot))}], [])]
             oj_items);
        expect_refuted "duplicate local witness target"
          "witness for local h is malformed"
          (with_defs
             [("h", loc_h),
              ([{wvar = e_v; wdef = WEq (Alien (Lattice_term LatticeDefs.Bot))};
                {wvar = e_v; wdef = WEq (Alien (Lattice_term LatticeDefs.Bot))}], [])]
             oj_items);
        expect_refuted "non-index sort local witness"
          "witness for local h is malformed"
          (with_defs
             [("h", loc_h), ([{wvar = n_v; wdef = WEq (Alien (Num_term (NumDefs.Cst (0, 1))))}], [])]
             oj_items);
        expect_refuted "WAbs in local witness"
          "witness for local h is malformed"
          (with_defs
             [("h", loc_h), ([{wvar = e_v; wdef = WAbs (NumDefs.Cst (0, 1))}], [])]
             oj_items);
        expect_refuted "WScheme in local witness"
          "witness for local h is malformed"
          (with_defs
             [("h", loc_h), ([{wvar = e_v; wdef = WEq (TVar h_v)}], [(h_v, WScheme f_v)])]
             oj_items);
        expect_refuted "WScope referencing own vs in local witness"
          "witness for local h is malformed"
          (with_defs
             [("h", loc_h), ([{wvar = e_v; wdef = WEq (TVar h_v)}], [(h_v, WScope f_v)])]
             oj_items);
        expect_refuted "raw unmapped variable in local witness"
          "witness for local h is malformed"
          (with_defs
             [("h", loc_h), ([{wvar = e_v; wdef = WEq (TVar g_v)}], [])]
             oj_items);
        expect_refuted "wrong sort term in local witness"
          "witness for local h is malformed"
          (with_defs
             [("h", loc_h), ([{wvar = e_v; wdef = WEq (Alien (Order_term OrderDefs.Bot))}], [])]
             oj_items);
        expect_refuted "undeclared lattice constant in local witness"
          "Undeclared lattice constant Ghost"
          (with_defs
             [("h", loc_h), ([{wvar = e_v; wdef = WEq (Alien (Lattice_term (LatticeDefs.Const "Ghost")))}], [])]
             oj_items);

        (* 2. Direct Infer.solved_index_witnesses / Checker parity for outer_join,
              inhabited-constrained local let rec, and GADT pattern-var non-regression. *)
        let oj_witnessed, _ = attach_solved_index_witnesses oj_items in
        assert_equal ~msg:"outer_join emits one local definition witness for h"
          ~printer:string_of_int 1
          (List.length (List.filter (fun ((k, _), _) -> k = "h") (defs_of oj_witnessed)));
        Checker.check_program oj_witnessed;
        expect_refuted "stripping definition witness from outer_join restores refusal"
          "lattice existential requires a term witness" (with_defs [] oj_witnessed);

        (* Local let rec unused in e2 whose free variable is constrained only by
           inhabited: A ≤ f ∧ f ≤ e forces A ≤ e (e = Bot would be refuted). *)
        let inhab_only_item =
          let h_sch =
            [f_v],
            [lat_leq (LatticeDefs.Const "A") (LatticeDefs.LVar f_v);
             lat_leq (LatticeDefs.LVar f_v) (LatticeDefs.LVar e_v)],
            Fun (cap (TVar e_v), bool_typ) in
          let h_body = Lam (None, [One dummy_loc, [], Cons (CNam "True", [], dummy_loc)], dummy_loc) in
          let body =
            Lam (None, [One dummy_loc, [],
                        Letrec (None, (h_sch, true, Inferred), "h", h_body,
                                Cons (CNam "True", [], dummy_loc), loc_h)], dummy_loc) in
          ILetRecVal (None, "inhab_only", body, ([], [], Fun (bool_typ, bool_typ)),
                      [], no_choices, Written, dummy_loc) in
        let inhab_items = lat_decls @ [inhab_only_item] in
        expect_refuted "unwitnessed inhab_only"
          "lattice existential requires a term witness" inhab_items;
        let inhab_witnessed, _ = attach_solved_index_witnesses inhab_items in
        Checker.check_program inhab_witnessed;

        (* A free variable of a local let rec that equals the index of a match
           arm. The witness names that index by the arm's pattern (#1356). *)
        let gadt_decls = annotated {|
lattice A
datatype Cap : lattice
datatype Box
datacons MkBox : ∀e. Cap e ⟶ Box
|} in
        let gadt_item =
          let h_sch =
            [f_v], [lat_leq (LatticeDefs.LVar e_v) (LatticeDefs.LVar f_v)],
            Fun (cap (TVar e_v), bool_typ) in
          let h_body = Lam (None, [One dummy_loc, [], Cons (CNam "True", [], dummy_loc)], dummy_loc) in
          let arm_body =
            Letrec (None, (h_sch, true, Inferred), "h", h_body,
                    App (Var ("h", loc_c2), Var ("x", dummy_loc), dummy_loc), loc_h) in
          let body =
            Lam (None, [PCons (CNam "MkBox", [PVar ("x", dummy_loc)], dummy_loc), [], arm_body],
                 dummy_loc) in
          ILetRecVal (None, "unbox_local", body, ([], [], Fun (TCons (CNam "Box", []), bool_typ)),
                      [], no_choices, Written, dummy_loc) in
        let gadt_witnessed, _ = attach_solved_index_witnesses (gadt_decls @ [gadt_item]) in
        Checker.check_program gadt_witnessed;
        let arm = PCons (CNam "MkBox", [PVar ("x", dummy_loc)], dummy_loc) in
        (match defs_of gadt_witnessed with
         | [("h", _), ([{wvar; wdef = WEq (TVar ph)}], [ph', WOpened (p, "x", [0])])] ->
           assert_equal e_v wvar;
           assert_equal ph ph';
           assert_equal arm p;
           (* The checker compares patterns physically, so an equal one of an arm
              that does not enclose [h] names nothing. *)
           let with_ref r = with_defs
               [("h", loc_h), ([{wvar; wdef = WEq (TVar ph)}], [ph, r])]
               gadt_witnessed in
           Checker.check_program (with_ref (WOpened (p, "x", [0])));
           List.iter (fun r ->
               expect_refuted "a reference outside the enclosing arms"
                 "witness for local h is malformed" (with_ref r))
             [WOpened (arm, "x", [0]); WOpened (p, "y", [0]); WOpened (p, "x", [1])]
         | _ -> assert_failure "expected one witness for h, the index of the arm");

        (* 3. Guarded local MkL / MkC bindings with dead numeric arm: constant
              dead guard (0 <= 0) and outer-guard-implied dead arm (x <= 0 under
              n <= 0), plus strip/corrupt and reachable-incompatible controls. *)
        let dead_ord_outer = annotated {|
order P <= Q
datatype Level : order
datacons MkL : ∀o. Level o
external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
external let use_p : Level P → Integer 0 = "fun _ -> 0"
external let use_q : Level Q → Integer 0 = "fun _ -> 0"
let rec f : ∀n. Integer n → Integer 0 = fun x ->
  if 1 <= x then need_pos x
  else
    let v = MkL in
    if x <= 0 then use_p v else use_q v
|} in
        expect_refuted "unwitnessed dead_ord_outer"
          "order existential requires a term witness" dead_ord_outer;
        let dead_ord_witnessed, dead_ord_uses = attach_solved_index_witnesses dead_ord_outer in
        assert_equal ~msg:"MkL receives a use witness" ~printer:string_of_int 1
          (List.length (List.filter (fun ((k, _), _) -> k = "MkL") dead_ord_uses));
        Checker.check_program dead_ord_witnessed;
        expect_refuted "stripping MkL witness restores refusal"
          "order existential requires a term witness" (strip_uses dead_ord_witnessed);
        let corrupt_ord = List.map (function
            | ILetRecVal (d, x, e, s, tests, ch, p, l) ->
              let uses = List.map (fun (key, (ws, refs)) ->
                  key, (List.map (fun w ->
                      {w with wdef = WEq (Alien (Order_term (OrderDefs.Const "Q")))}) ws, refs))
                  ch.uses in
              ILetRecVal (d, x, e, s, tests, {ch with uses}, p, l)
            | item -> item) dead_ord_witnessed in
        expect_refuted "corrupt MkL witness Q is refuted" "Q = P" corrupt_ord;

        let live_incompat_ord = annotated {|
order P <= Q
datatype Level : order
datacons MkL : ∀o. Level o
external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
external let use_p : Level P → Integer 0 = "fun _ -> 0"
external let use_q : Level Q → Integer 0 = "fun _ -> 0"
let rec f : ∀n. Integer n → Integer 0 = fun x ->
  if 1 <= x then need_pos x
  else
    let v = MkL in
    if 0 <= x then use_p v else use_q v
|} in
        let live_incompat_w, live_incompat_uses = attach_solved_index_witnesses live_incompat_ord in
        assert_equal ~msg:"reachable incompatible arms emit no MkL witness"
          ~printer:string_of_int 0
          (List.length (List.filter (fun ((k, _), _) -> k = "MkL") live_incompat_uses));
        expect_refuted "reachable incompatible arms stay refused without witness"
          "order existential requires a term witness" live_incompat_w;
        let mkl_loc = single_use_loc "MkL" live_incompat_ord in
        let forced_live_p = List.map (function
            | ILetRecVal (d, x, e, s, tests, ch, p, l) ->
              let uses = [("MkL", mkl_loc),
                          ([{wvar = o_v; wdef = WEq (Alien (Order_term (OrderDefs.Const "P")))}], [])] in
              ILetRecVal (d, x, e, s, tests, {ch with uses}, p, l)
            | item -> item) live_incompat_ord in
        expect_refuted "forced MkL witness P is refuted on reachable else arm"
          "P = Q" forced_live_p;

        (* 4. No legal term witness at a local let rec stays refused:
              (a) Lattice Boolean-complement trap (∀g. ∃e. Top ≤ g ⊔ e ∧ g ⊓ e ≤ Bot),
              (b) Order case-split trap (order A ≤ C, B ≤ C; ∀o. ∃p. (A ≤ o ⇒ p = C) ∧ (o ≤ B ⇒ p = B)). *)
        let comp_decls = annotated {|
lattice A <= B <= C
datatype L : lattice
external let use_comp : ∀e, h[\top <= e \/ h && e /\ h <= \bot]. L e → L h → Bool = "fun _ _ -> true"
|} in
        let comp_item =
          let h_sch =
            [f_v],
            [lat_leq LatticeDefs.Top (LatticeDefs.Join (LatticeDefs.LVar g_v, LatticeDefs.LVar e_v));
             lat_leq (LatticeDefs.Meet (LatticeDefs.LVar g_v, LatticeDefs.LVar e_v)) LatticeDefs.Bot;
             lat_leq (LatticeDefs.LVar e_v) (LatticeDefs.LVar f_v)],
            Fun (TCons (CNam "L", [TVar g_v]), bool_typ) in
          let h_body = Lam (None, [One dummy_loc, [], Cons (CNam "True", [], dummy_loc)], dummy_loc) in
          let body =
            Lam (None, [PVar ("x", dummy_loc), [],
                        Letrec (None, (h_sch, true, Inferred), "h", h_body,
                                App (Var ("h", loc_c2), Var ("x", dummy_loc), dummy_loc), loc_h)],
                 dummy_loc) in
          ILetRecVal (None, "local_comp", body,
                      ([g_v], [], Fun (TCons (CNam "L", [TVar g_v]), bool_typ)),
                      [], no_choices, Written, dummy_loc) in
        let comp_witnessed, _ = attach_solved_index_witnesses (comp_decls @ [comp_item]) in
        assert_equal ~msg:"Boolean-complement local let rec emits no definition witness"
          ~printer:string_of_int 0 (List.length (defs_of comp_witnessed));
        expect_refuted "Boolean-complement local let rec stays refused"
          "lattice existential requires a term witness" comp_witnessed;

        let ord_noterm_decls = annotated {|
order A <= C, B <= C
datatype Level : order
datatype Gate : order
datacons GA : ∀o[A <= o]. Gate o
datacons GB : ∀o[o <= B]. Gate o
external let eq_c : Level C → Bool = "fun _ -> true"
external let eq_b : Level B → Bool = "fun _ -> true"
|} in
        let ord_noterm_item =
          let level v = TCons (CNam "Level", [TVar v]) in
          let h_sch =
            [VNam (Order_sort, "q")], [],
            Fun (bool_typ, level p_v) in
          let call_h = App (Var ("h", loc_c2), Cons (CNam "True", [], dummy_loc), dummy_loc) in
          let match_gate =
            App (Lam (None,
                      [PCons (CNam "GA", [], dummy_loc), [],
                       App (Var ("eq_c", loc_c1), call_h, dummy_loc);
                       PCons (CNam "GB", [], dummy_loc), [],
                       App (Var ("eq_b", loc_c1), call_h, dummy_loc)], dummy_loc),
                 Var ("g", dummy_loc), dummy_loc) in
          let body =
            Lam (None, [PVar ("g", dummy_loc), [],
                        Letrec (None, (h_sch, true, Inferred), "h",
                                Lam (None, [One dummy_loc, [],
                                            App (Var ("h", loc_c1), Cons (CNam "True", [], dummy_loc), dummy_loc)],
                                     dummy_loc),
                                match_gate, loc_h)], dummy_loc) in
          ILetRecVal (None, "local_ord_noterm", body,
                      ([o_v], [], Fun (TCons (CNam "Gate", [TVar o_v]), bool_typ)),
                      [], no_choices, Written, dummy_loc) in
        let ord_noterm_w, _ = attach_solved_index_witnesses (ord_noterm_decls @ [ord_noterm_item]) in
        assert_equal ~msg:"order case-split local let rec emits no definition witness"
          ~printer:string_of_int 0 (List.length (defs_of ord_noterm_w));
        expect_refuted "order case-split local let rec stays refused"
          "order existential requires a term witness" ord_noterm_w;

        (* 5. Local-review regressions:
              (a) Numeric coefficient overflow in one_point does not abort witness export.
              (b) Ground branch conclusion under a witness-dependent premise constrains the witness.
              (c) Eqty-encoded order equalities in local let rec inhabitation constrain the witness. *)
        let big_k = 1 lsl 40 in
        let ovf_decls = annotated (Printf.sprintf {|
order P <= Q
datatype Level : order
datacons MkL : ∀o. Level o
external let big_use : ∀i, o[0 ≤ %d * i ∧ P ≤ o]. Integer i → Level o → Bool = "fun _ _ -> true"
|} big_k) in
        let n_ovf = num_v "n" in
        let ovf_item =
          let body =
            Lam (None, [PVar ("x", dummy_loc), [],
                        App (App (Var ("big_use", loc_c1),
                                  NumCoef (big_k, Var ("x", dummy_loc), dummy_loc), dummy_loc),
                             Cons (CNam "MkL", [], loc_c2), dummy_loc)], dummy_loc) in
          ILetRecVal (None, "ovf_witness", body,
                      ([n_ovf], [A (Num_atom (NumDefs.Leq (NumDefs.Cst (0, 1),
                                                           NumDefs.Lin (1, 1, n_ovf), dummy_loc)))],
                       Fun (TCons (integertype, [TVar n_ovf]), bool_typ)),
                      [], no_choices, Written, dummy_loc) in
        let ovf_w, ovf_uses = attach_solved_index_witnesses (ovf_decls @ [ovf_item]) in
        assert_bool "overflowing numeric call still exports order witness" (ovf_uses <> []);
        Checker.check_program ovf_w;

        let ground_branch_items = annotated {|
order P <= Q
datatype Level : order
datacons IsP : Level P
datacons IsQ : Level Q
datacons MkL : ∀o. Level o
external let need_q : Level Q → Bool = "fun _ -> true"
let rec avoid_p : Bool → Bool = fun _ ->
  let v = MkL in
  match v with
  | IsP -> need_q IsP
  | IsQ -> True
|} in
        let gb_w, gb_uses = attach_solved_index_witnesses ground_branch_items in
        assert_bool "ground branch conclusion forces MkL witness away from P" (gb_uses <> []);
        Checker.check_program gb_w;

        let eqty_inhab_decls = annotated {|
order P <= Q
datatype Level : order
|} in
        let f_ord = VNam (Order_sort, "q") in
        let eqty_inhab_item =
          let h_sch =
            [f_ord],
            [Eqty (TVar f_ord, TVar p_v, dummy_loc);
             Eqty (TVar f_ord, Alien (Order_term (OrderDefs.Const "Q")), dummy_loc)],
            Fun (TCons (CNam "Level", [TVar p_v]), bool_typ) in
          let h_body = Lam (None, [One dummy_loc, [], Cons (CNam "True", [], dummy_loc)], dummy_loc) in
          let body =
            Lam (None, [One dummy_loc, [],
                        Letrec (None, (h_sch, true, Inferred), "h", h_body,
                                Cons (CNam "True", [], dummy_loc), loc_h)], dummy_loc) in
          ILetRecVal (None, "eqty_inhab", body, ([], [], Fun (bool_typ, bool_typ)),
                      [], no_choices, Written, dummy_loc) in
        let eqty_w, _ = attach_solved_index_witnesses (eqty_inhab_decls @ [eqty_inhab_item]) in
        assert_equal ~msg:"Eqty-encoded inhabitation emits definition witness for h"
          ~printer:string_of_int 1 (List.length (defs_of eqty_w));
        Checker.check_program eqty_w;

        (* 6. Review checkpoint regressions:
              (a) Compound lattice witness seeded from a witness-dependent branch conclusion.
              (b) Nested WAll and WScope_frame probes retain sibling numeric facts,
                  while a reachable incompatible continuation stays refused. *)
        let cap_decls lattice = Printf.sprintf {|
lattice %s
datatype Cap : lattice
datacons MkC : ∀e. Cap e
|} lattice in
        let gate ?(extra="") lattice guard =
          cap_decls lattice ^ extra ^
          Printf.sprintf "datacons Gate : ∀e, f[%s]. Cap f ⟶ Cap e\n" guard in
        let dyn_compound_items = annotated (cap_decls "A" ^ {|datacons Gate : ∀e, f[e ≤ f]. Cap e
external let consume : ∀g. Cap g → Cap (g ⊔ A) → Bool = "fun _ _ -> true"
let rec check_gate : ∀g. Cap g → Bool = fun x ->
  let v = MkC in
  match v with
  | Gate -> consume x v
  | MkC -> True
|}) in
        expect_refuted "unwitnessed dynamic compound lattice witness"
          "lattice existential requires a term witness" dyn_compound_items;
        let dyn_w, dyn_uses = attach_solved_index_witnesses dyn_compound_items in
        assert_equal ~msg:"MkC exports compound witness g ⊔ A"
          ~printer:string_of_int 1
          (List.length (List.filter (fun ((k, _), _) -> k = "MkC") dyn_uses));
        Checker.check_program dyn_w;

        (* Confirm-review regressions for compound lattice seeding under dynamic
           guards: (i) witness-independent conclusion needing the dynamic premise,
           (ii) mixed static + dynamic premises, (iii) witness-dependent
           conclusions only, and (iv) synthesized join from separate bounds. *)
        let single_gate guard consume =
          gate "A" guard ^ Printf.sprintf {|external let consume : %s = "fun _ _ _ -> true"
let rec check_gate : ∀g. Cap g → Bool = fun x ->
  let v = MkC in
  match v with
  | Gate y -> consume x v y
  | MkC -> True
|} consume in
        List.iter (fun (label, guard, consume) ->
            let items = annotated (single_gate guard consume) in
            expect_refuted ("unwitnessed " ^ label)
              "lattice existential requires a term witness" items;
            let w_items, w_uses = attach_solved_index_witnesses items in
            assert_equal ~msg:(label ^ ": MkC exports compound witness")
              ~printer:string_of_int 1
              (List.length (List.filter (fun ((k, _), _) -> k = "MkC") w_uses));
            Checker.check_program w_items)
          [ "dynamic guard with witness-independent conclusion g ⊔ A ≤ f",
            "e ≤ f", "∀g, f[g ⊔ A ≤ f]. Cap g → Cap (g ⊔ A) → Cap f → Bool";
            "mixed static and dynamic premises e ≤ f ∧ A ≤ f",
            "e ≤ f ∧ A ≤ f", "∀g, f[A ≤ f]. Cap g → Cap (g ⊔ A) → Cap f → Bool";
            "witness-dependent conclusions h ≤ f ∧ h ≤ g ⊔ A ∧ g ⊔ A ≤ h",
            "e ≤ f", "∀g, f, h[h ≤ f ∧ h ≤ g ⊔ A ∧ g ⊔ A ≤ h]. Cap g → Cap h → Cap f → Bool";
            "synthesized join from separate bounds g ≤ h ∧ A ≤ h ∧ h ≤ f",
            "e ≤ f", "∀g, f, h[g ≤ h ∧ A ≤ h ∧ h ≤ f]. Cap g → Cap h → Cap f → Bool" ];

        (* Six-variable guarded lattice components with an irrelevant compound
           term in either bp or br must not blow past the guarded step budget. *)
        List.iter (fun (label, src) ->
            let items = annotated src in
            expect_refuted ("unwitnessed " ^ label)
              "lattice existential requires a term witness" items;
            let w_items, w_uses = attach_solved_index_witnesses items in
            assert_equal ~msg:(label ^ ": all six MkC sites export witnesses")
              ~printer:string_of_int 6
              (List.length (List.filter (fun ((k, _), _) -> k = "MkC") w_uses));
            Checker.check_program w_items)
          [ "six-variable guard with compound term in bp",
            gate "A, B" "e ≤ f ∧ A ⊔ B ≤ f" ^ {|external let consume :
  Cap B → Cap B → Cap B → Cap B → Cap B → Cap B → Bool =
  "fun _ _ _ _ _ _ -> true"
let rec check_gate : Bool → Bool = fun _ ->
  let v1 = MkC in let v2 = MkC in let v3 = MkC in
  let v4 = MkC in let v5 = MkC in let v6 = MkC in
  match v1 with
  | Gate y -> consume v1 v2 v3 v4 v5 v6
  | MkC -> True
|};
            "six-variable guard with compound term in br",
            gate "A, B" "e ≤ f ∧ A ≤ f" ^ {|external let consume :
  ∀f[A ⊔ B ≤ f]. Cap B → Cap B → Cap B → Cap B → Cap B → Cap B → Cap f → Bool =
  "fun _ _ _ _ _ _ _ -> true"
let rec check_gate : Bool → Bool = fun _ ->
  let v1 = MkC in let v2 = MkC in let v3 = MkC in
  let v4 = MkC in let v5 = MkC in let v6 = MkC in
  match v1 with
  | Gate y -> consume v1 v2 v3 v4 v5 v6 y
  | MkC -> True
|};
            "six-variable guard matching v3 with single 6-var conclusion",
            gate "A, B, C, D" "e ≤ f ∧ A ≤ f" ^ {|external let consume :
  ∀e1, e2, e3, e4, e5, e6, f[
    A ⊔ e1 ⊔ e2 ⊔ e4 ⊔ e5 ⊔ e6 ≤ e3].
  Cap e1 → Cap e2 → Cap e3 → Cap e4 → Cap e5 → Cap e6 → Cap f → Bool =
  "fun _ _ _ _ _ _ _ -> true"
let rec check_gate : Bool → Bool = fun _ ->
  let v1 = MkC in let v2 = MkC in let v3 = MkC in
  let v4 = MkC in let v5 = MkC in let v6 = MkC in
  match v3 with
  | Gate y -> consume v1 v2 v3 v4 v5 v6 y
  | MkC -> True
|};
            "six-variable guard with A ⊔ B solved via branch-solver fallback",
            gate "A, B, C" "e ≤ f ∧ A ≤ f" ^ {|external let consume :
  ∀e1, e2, e3, e4, e5, e6, f[
    A ≤ f ∧ A ⊔ B ≤ e1 ⊓ e2 ⊓ e3 ⊓ e4 ⊓ e5 ⊓ e6].
  Cap e1 → Cap e2 → Cap e3 → Cap e4 → Cap e5 → Cap e6 → Cap f → Bool =
  "fun _ _ _ _ _ _ _ -> true"
let rec check_gate : Bool → Bool = fun _ ->
  let v1 = MkC in let v2 = MkC in let v3 = MkC in
  let v4 = MkC in let v5 = MkC in let v6 = MkC in
  match v1 with
  | Gate y -> consume v1 v2 v3 v4 v5 v6 y
  | MkC -> True
|};
            "six-variable guard matching v3 with dynamic first-branch seed A ⊔ B",
            gate "A, B, C, D" "e ≤ f ∧ A ≤ f" ^ {|external let consume :
  ∀e1, e2, e3, e4, e5, e6, f[
    A ⊔ B ⊔ e1 ⊔ e2 ⊔ e4 ⊔ e5 ⊔ e6 ≤ e3 ∧ e3 ≤ A ⊔ B].
  Cap e1 → Cap e2 → Cap e3 → Cap e4 → Cap e5 → Cap e6 → Cap f → Bool =
  "fun _ _ _ _ _ _ _ -> true"
let rec check_gate : Bool → Bool = fun _ ->
  let v1 = MkC in let v2 = MkC in let v3 = MkC in
  let v4 = MkC in let v5 = MkC in let v6 = MkC in
  match v3 with
  | Gate y -> consume v1 v2 v3 v4 v5 v6 y
  | MkC -> True
|};
            "six-variable guard with Static arm before Gate preserving first-branch seed",
            gate ~extra:"datacons Static : ∀e, f[A ≤ f]. Cap f ⟶ Cap e\n"
              "A, B, C" "e ≤ f ∧ A ≤ f" ^ {|external let consume_static :
  ∀e1, e2, e3, e4, e5, e6, f[
    A ⊔ B ≤ e1 ⊓ e2 ⊓ e3 ⊓ e4 ⊓ e5 ⊓ e6].
  Cap e1 → Cap e2 → Cap e3 → Cap e4 → Cap e5 → Cap e6 → Cap f → Bool =
  "fun _ _ _ _ _ _ _ -> true"
external let consume :
  ∀e1, e2, e3, e4, e5, e6, f[
    A ≤ e1 ⊓ e2 ⊓ e3 ⊓ e4 ⊓ e5 ⊓ e6].
  Cap e1 → Cap e2 → Cap e3 → Cap e4 → Cap e5 → Cap e6 → Cap f → Bool =
  "fun _ _ _ _ _ _ _ -> true"
let rec check_gate : Bool → Bool = fun _ ->
  let v1 = MkC in let v2 = MkC in let v3 = MkC in
  let v4 = MkC in let v5 = MkC in let v6 = MkC in
  match v1 with
  | Static y -> consume_static v1 v2 v3 v4 v5 v6 y
  | Gate y -> consume v1 v2 v3 v4 v5 v6 y
  | MkC -> True
|} ];

        let nested_num_header = {|
order P <= Q
datatype Level : order
datacons MkL : ∀o. Level o
external let need_pos : ∀k[1 ≤ k]. Integer k → Integer 0 = "fun _ -> 0"
external let use_p : Level P → Integer 0 = "fun _ -> 0"
external let use_q : Level Q → Integer 0 = "fun _ -> 0"
external let zero : ∀k[0 ≤ k ∧ k ≤ 0]. Bool → Integer k = "fun _ -> 0"
let rec f : ∀n. Integer n → Integer 0 = fun x ->
  let v = MkL in
  if 1 <= x then need_pos x
  else
    let y = zero True in
|} in
        let nested_wall_items = annotated (nested_num_header ^
          "    if 0 <= x then use_p v else (if y <= 0 then use_p v else use_q v)\n") in
        expect_refuted "unwitnessed nested WAll with sibling zero"
          "order existential requires a term witness" nested_wall_items;
        let nw_w, nw_uses = attach_solved_index_witnesses nested_wall_items in
        assert_equal ~msg:"nested WAll exports MkL witness" ~printer:string_of_int 1
          (List.length (List.filter (fun ((k, _), _) -> k = "MkL") nw_uses));
        Checker.check_program nw_w;

        let nested_frame_items = annotated (nested_num_header ^
          "    let rec h : Bool → Integer 0 = fun _ -> if y <= 0 then use_p v else use_q v in\n\
          \    h True\n") in
        expect_refuted "unwitnessed nested WScope_frame with sibling zero"
          "order existential requires a term witness" nested_frame_items;
        let nf_w, nf_uses = attach_solved_index_witnesses nested_frame_items in
        assert_equal ~msg:"nested WScope_frame exports MkL witness" ~printer:string_of_int 1
          (List.length (List.filter (fun ((k, _), _) -> k = "MkL") nf_uses));
        Checker.check_program nf_w;

        let nested_live_bad_items = annotated (nested_num_header ^
          "    if 0 <= x then use_p v else (if y <= x then use_p v else use_q v)\n") in
        let nlb_w, nlb_uses = attach_solved_index_witnesses nested_live_bad_items in
        assert_equal ~msg:"reachable nested incompatible arms emit no MkL witness"
          ~printer:string_of_int 0
          (List.length (List.filter (fun ((k, _), _) -> k = "MkL") nlb_uses));
        expect_refuted "reachable nested incompatible arms stay refused"
          "order existential requires a term witness" nlb_w);
    "#1387: a witness does not make the checker accept a false type" >:::
      (let refutes label substrs items =
         match Checker.check_program items with
         | () -> assert_failure ("checker accepted " ^ label)
         | exception Checker.Rejected {msg; refuted; _} ->
           assert_bool (label ^ " was undecided:\n" ^ msg) refuted;
           List.iter (fun s -> assert_bool (Printf.sprintf "%s: expected %S in:\n%s" label s msg)
                         (contains msg s)) substrs in
       let choose change = List.map (function
           | ILetVal (d, p, e, s, ss, ch, prov, l) ->
             ILetVal (d, p, e, s, ss, {ch with definitions = change ch.definitions}, prov, l)
           | item -> item) in
       let atom sort a b = match sort with
         | Order_sort -> A (Order_atom (OrderDefs.Leq (OrderDefs.OVar a, b, dummy_loc)))
         | _ ->
           let b = match b with
             | OrderDefs.Const c -> LatticeDefs.Const c
             | OrderDefs.OVar v -> LatticeDefs.LVar v
             | OrderDefs.Bot -> LatticeDefs.Bot | OrderDefs.Top -> LatticeDefs.Top in
           A (Lattice_atom (LatticeDefs.Leq (LatticeDefs.LVar a, b, dummy_loc))) in
       let const sort c = match sort with
         | Order_sort -> Alien (Order_term (OrderDefs.Const c))
         | _ -> Alien (Lattice_term (LatticeDefs.Const c)) in
       List.map (fun (name, sort, v) ->
           name ^ ": the variable of a pattern" >:: (fun () ->
             let source = TestFixtures.replace_all ~sub:"%o" ~by:v (name ^ {| Low ≤ Mid ≤ High
datatype Lev : |} ^ name ^ {|
external let need : ∀%o[%o ≤ Mid]. Lev %o → Bool = "fun _ -> true"
let a, b = (fun x -> need x), 1
|}) in
             let items = infer_source source in
             Checker.check_program items;
             let unnamed = name ^ " existential requires a term witness" in
             refutes "no witnesses" [unnamed; ", in the type of a"; ", in the type of b"]
               (choose (fun _ -> []) items);
             let own = VNam (sort, v) in
             let publish phi t = List.map (function
                 | ILetVal (d, p, e, s, ss, ch, prov, l) ->
                   let sch = [own], phi, Fun (TCons (CNam "Lev", [t]), TCons (booltype, [])) in
                   ILetVal (d, p, e, s,
                            List.map (fun (x, s) -> x, if x = "a" then sch else s) ss,
                            ch, prov, l)
                 | item -> item) items in
             (* The witness of [a] is the index of its own scheme. *)
             let named phi t = choose (List.map (function
                 | ("a", l), ([w], _) ->
                   let ph = VNam (sort, v ^ "9") in
                   ("a", l), ([{w with wdef = WEq (TVar ph)}], [ph, WScope own])
                 | d -> d)) (publish phi t) in
             Checker.check_program (named [atom sort own (OrderDefs.Const "Mid")] (TVar own));
             refutes "a bound that is lost" ["(requirement), in the type of a"]
               (named [] (TVar own));
             refutes "a bound that is too weak" ["(requirement), in the type of a"]
               (named [atom sort own (OrderDefs.Const "High")] (TVar own));
             (* The witness is then not the index of the published type. *)
             refutes "a constant outside the bound" ["(type), in the type of a"]
               (named [atom sort own (OrderDefs.Const "Mid")] (const sort "High"));
             let set term refs = choose (List.map (function
                 | ("a", l), ([w], _) -> ("a", l), ([{w with wdef = WEq term}], refs)
                 | d -> d)) items in
             refutes "a wrong constant" ["(type), in the type of a"]
               (set (const sort "Mid") []);
             refutes "a constant that breaks the guard" ["(requirement), in the type of a"]
               (set (const sort "High") []);
             let ph = VNam (sort, v ^ "9") and stranger = VNam (sort, v ^ "8") in
             let malformed = "the search's witness for the type of a is malformed" in
             refutes "a variable of no scheme" [malformed]
               (set (TVar ph) [ph, WScope stranger]);
             refutes "a variable without a reference" [malformed] (set (TVar ph) []);
             (* An index term around a variable of another sort. *)
             let num = VNam (Int_sort, "k") and ph = VNam (Int_sort, "k9") in
             let wrapped = match sort with
               | Order_sort -> Alien (Order_term (OrderDefs.OVar ph))
               | _ -> Alien (Lattice_term (LatticeDefs.LVar ph)) in
             refutes "a variable of another sort" [malformed]
               (List.map (function
                    | ILetVal (d, p, e, s, ss, ch, prov, l) ->
                      ILetVal (d, p, e, s, List.map (fun (x, (vs, phi, ty)) ->
                          x, ((if x = "a" then num :: vs else vs), phi, ty)) ss, ch, prov, l)
                    | item -> item) (set wrapped [ph, WScope num]))))
         ["order", Order_sort, "o"; "lattice", Lattice_sort, "e"]
       @ ["a local function over a compound index" >:: (fun () ->
           let items = infer_source {|
lattice Low ≤ High, Mid
datatype Lev : lattice
datatype P
datacons Pack : ∀f. Lev (f ⊔ Mid) ⟶ P
external let leq : ∀f, g[g ≤ f]. Lev g → Lev f → () = "fun _ _ -> ()"
let f = fun p -> match p with Pack w -> let rec h y = leq y w in h w
|} in
           Checker.check_program items;
           refutes "no witnesses" ["lattice existential requires a term witness"]
             (choose (fun _ -> []) items);
           let rec weaken change = function
             | Letrec (d, (s, r, prov), x, e1, e2, l) ->
               Letrec (d, (change s, r, prov), x, e1, e2, l)
             | Lam (a, [p, gs, e], l) -> Lam (a, [p, gs, weaken change e], l)
             | App (e, e', l) -> App (weaken change e, e', l)
             | e -> e in
           let with_type change = List.map (function
               | ILetVal (d, p, e, s, ss, ch, prov, l) ->
                 ILetVal (d, p, weaken change e, s, ss, ch, prov, l)
               | item -> item) items in
           Checker.check_program (with_type Fun.id);
           (* [h] then takes an argument that [leq] refuses. *)
           refutes "a bound that is lost" ["requirement of leq"]
             (with_type (fun (vs, phi, ty) -> vs, List.map (function
                  | A (Lattice_atom (LatticeDefs.Leq (_, b, l))) ->
                    A (Lattice_atom (LatticeDefs.Leq (LatticeDefs.Bot, b, l)))
                  | a -> a) phi, ty));
           refutes "a bound that is too weak" ["requirement of leq"]
             (with_type (fun (vs, phi, ty) -> vs, List.map (function
                  | A (Lattice_atom (LatticeDefs.Leq (a, b, l))) ->
                    A (Lattice_atom (LatticeDefs.Leq
                                       (a, LatticeDefs.Join (b, LatticeDefs.Const "High"), l)))
                  | a -> a) phi, ty));
           let rewire ?term change = choose (List.map (function
               | ("h", l), ([w], [ph, WOpened (p, x, path)]) ->
                 ("h", l), ([match term with Some t -> {w with wdef = WEq t} | None -> w],
                            [ph, WOpened (p, x, change path)])
               | _ -> assert_failure "expected one witness for h, through the arm")) items in
           Checker.check_program (rewire Fun.id);
           refutes "a wrong witness" ["requirement of"]
             (rewire ~term:(const Lattice_sort "High") Fun.id);
           List.iter (fun change ->
               refutes "a path to no variable" ["witness for local h is malformed"]
                 (rewire change))
             [(fun _ -> [0]); (fun _ -> [0; 1]); (fun _ -> [0; 2]); (fun path -> path @ [0])])]);
    "#468: checker accepts written schemes of false-refusal fixtures" >:: (fun () ->
        (* Both schemes are valid contracts that the current search strengthens
           non-minimally (#349): [outer_lat] has witness [f = e ⊔ B], and
           [global_const_source]'s [run] satisfies its postcondition at [l = 0]
           for every [(i, n, k)] in the written domain. *)
        let outer_lat_items = annotated {|
lattice A ≤ Top, B ≤ Top
datatype Cap : lattice
datacons CTop : Cap Top
external let make_cap_ab : ∀e[A ≤ e ∧ B ≤ e]. Bool → Cap e = "fun _ -> CTop"
let rec outer_lat : ∀e[A ≤ e]. Cap e → Bool = fun x ->
  let rec h : ∀f[e ≤ f ∧ B ≤ f]. Cap e → Cap f = fun _ -> make_cap_ab True in
  let _ = h x in True
|} in
        let outer_lat_witnessed, _ = attach_solved_index_witnesses outer_lat_items in
        (match Checker.check_program outer_lat_witnessed with
         | () -> ()
         | exception Checker.Rejected {msg; _} -> assert_failure msg);
        let global_const_run = {|
datatype Nat
datacons Z : Nat
datacons S : Nat ⟶ Nat
let rec run : ∀i,n,k[0≤i ∧ i≤1 ∧ 2≤n ∧ 0≤k ∧ k≤n ∧ min(k,1 + -i)≤0].
  Integer i → Integer n → Nat → ∃l[0≤l ∧ l≤i ∧ min(k+l + -n,n + -k)≤0]. Integer l =
  fun flag width -> efunction
  | Z -> 0
  | S d -> 0
|} in
        match Checker.check_program (annotated ~normalize:true global_const_run) with
        | () -> ()
        | exception Checker.Rejected {msg; _} -> assert_failure msg);
    guarded_witness_tests;
    "#545: Checker converts NumDefs.Projection_limit Expansion into undecided Rejected naming the item" >:: (fun () ->
        let _, _, rat_vars, rat_prod = TestFixtures.make_prod_source "x" "y" 65 in
        let _, _, int_vars, int_prod = TestFixtures.make_prod_source "n" "m" 65 in
        let exp_msg = NumDefs.solver_size_limit_msg NumDefs.Expansion in
        let assert_undecided label item_name expected_line f =
          match f () with
          | () -> assert_failure (label ^ ": expected Checker.Rejected (undecided)")
          | exception Checker.Rejected { refuted; msg; loc } ->
            assert_bool (label ^ ": expected refuted = false, got:\n" ^ msg) (not refuted);
            assert_bool (label ^ ": expected [undecided] in:\n" ^ msg)
              (contains msg "Checker: [undecided]");
            assert_bool (label ^ ": expected expansion limit message in:\n" ^ msg)
              (contains msg exp_msg);
            assert_bool (label ^ ": expected item name " ^ item_name ^ " in:\n" ^ msg)
              (contains msg item_name);
            assert_equal ~msg:(label ^ ": line") ~printer:string_of_int
              expected_line loc.Defs.beg_pos.Lexing.pos_lnum
          | exception exn ->
            assert_failure (label ^ ": expected Checker.Rejected, got " ^ Printexc.to_string exn) in
        (* 1. gen_item path: build an annotated item directly (bypassing parser
              check_source_sorts, as a library caller or inferred program does) so
              Checker.gen_item -> check_scheme_sorts -> NumDefs.term_sort expands
              a rational sum containing a 65x65 product. *)
        let lc2 = { dummy_loc with beg_pos = { dummy_loc.beg_pos with pos_lnum = 2 } } in
        let x_vars = List.init 65 (fun i -> VNam (Num_sort, Printf.sprintf "x%d" i))
        and y_vars = List.init 65 (fun j -> VNam (Num_sort, Printf.sprintf "y%d" j)) in
        let prod_term =
          NumDefs.Mul [
            NumDefs.Add (List.map (fun v -> NumDefs.Lin (1, 1, v)) x_vars);
            NumDefs.Add (List.map (fun v -> NumDefs.Lin (1, 1, v)) y_vars);
          ] in
        let sum_term = NumDefs.Add [prod_term; NumDefs.Cst (1, 1)] in
        let int_sum_ty = TCons (integertype, [Alien (Num_term sum_term)]) in
        let gen_items = [
          ILetRecVal (None, "large_gen",
                      Lam (None, [PVar ("v", lc2), [], Var ("v", lc2)], lc2),
                      (x_vars @ y_vars, [], Fun (int_sum_ty, int_sum_ty)),
                      [], no_choices, Written, lc2);
        ] in
        assert_undecided "gen_item (check_program)" "large_gen" 2
          (fun () -> Checker.check_program gen_items);
        assert_undecided "gen_item (check_candidate)" "large_gen" 2
          (fun () -> Checker.with_session (fun s -> Checker.check_candidate s gen_items));
        (* 2. Lin.of_term / Lin.add path: one_point_with simplifies Num prod = Num (0 + prod). *)
        let lin_items = annotated (Printf.sprintf
            "\nlet rec large_lin : ∀%s. Num (%s) → Num (0 + %s) = fun v -> v"
            rat_vars rat_prod rat_prod) in
        assert_undecided "Lin.of_term (check_program)" "large_lin" 2
          (fun () -> Checker.check_program lin_items);
        (* 3. Nonlinearity check path: two tied degree-2 summands force expansion in
              Checker.query's atom_has_nonlinear / f_has_nonlinear. *)
        let nl_items = annotated (Printf.sprintf
            "\nlet rec large_nl : ∀%s[0 ≤ %s + %s]. () → () = fun () -> ()"
            rat_vars rat_prod rat_prod) in
        assert_undecided "nonlinearity check (check_program)" "large_nl" 2
          (fun () -> Checker.check_program nl_items);
        (* 4. Smt poly_of_term path: non-closed validity obligation (universally
              quantified premise with assert false) passes gen_item, one_point, and
              nonlinearity check, then hits Smt.atom -> Smt.compared -> NumDefs.poly_of_term
              via exact scaling (forced by the fractional bound 1/2) on the general
              validity path of query before Smt.push. *)
        let smt_items = annotated (Printf.sprintf
            "\nlet rec large_smt : ∀%s[(1/2) ≤ %s]. () → () = fun () -> assert false"
            int_vars int_prod) in
        assert_undecided "Smt.compared (check_program)" "large_smt" 2
          (fun () -> Checker.check_program smt_items);
        (* A query aborted on expansion limit must keep push/pop balanced in the
           solver transcript and leave the session reusable. *)
        let ok_items = annotated "let rec ok : ∀n[0 ≤ n]. Integer n → Integer n = fun v -> v" in
        let (), lines =
          capture_solver_log (fun () ->
              Checker.with_session (fun s ->
                  assert_undecided "Smt.compared (session)" "large_smt" 2
                    (fun () -> Checker.check_candidate s smt_items);
                  Checker.check_candidate s ok_items)) in
        let count_line target =
          List.length (List.filter (fun l -> String.trim l = target) lines) in
        let pushes = count_line "(push 1)" and pops = count_line "(pop 1)" in
        assert_equal ~msg:"balanced push/pop in solver log after expansion limit"
          ~printer:string_of_int pushes pops;
        assert_bool "subsequent ok_items candidate ran at least one solver query" (pushes >= 1);
        (* 5. Invariant-derivation path: a failing obligation triggers derive_invariants_status
              on a datatype whose constructor compares two disjoint 46x46 (= 2,116-monomial)
              integer products (#0 <= #1 -> 4,232 > 4,096). Both check_program and
              check_candidate must report undecided Rejected naming the constructor, its
              location, and the expansion cause rather than losing the cause on bad. *)
        let inv_decls = TestFixtures.oversized_invariant_pair lc2 in
        let bad_items = annotated "\n\nlet rec bad : () → () = fun () -> assert false" in
        assert_undecided "derive_invariants (check_program)" "MkPair" 2
          (fun () -> Checker.check_program (inv_decls @ bad_items));
        assert_undecided "derive_invariants (check_candidate)" "MkPair" 2
          (fun () ->
             Checker.with_session ~declarations:inv_decls (fun s ->
                 Checker.commit_items s inv_decls;
                 Checker.check_candidate s bad_items));
        (* 6. Neighbouring 64x64 product fits the 4,096-monomial cap and still passes. *)
        let _, _, ok_int_vars, ok_int_prod = TestFixtures.make_prod_source "n" "m" 64 in
        let ok_64 = annotated (Printf.sprintf
            "\nlet rec ok_64 : ∀%s[0 ≤ %s]. () → () = fun () -> ()"
            ok_int_vars ok_int_prod) in
        Checker.check_program ok_64);
    "#663: checker accepts 65x65 integer preconditions and refutes reachable assert false" >:: (fun () ->
        let _, _, int_vars, int_prod = TestFixtures.make_prod_source "n" "m" 65 in
        let ok_65_src = Printf.sprintf
            "let rec ok_65 : ∀%s[0 ≤ %s]. () → () = fun () -> ()\n"
            int_vars int_prod in
        Checker.check_program (annotated ok_65_src);
        assert_equal None (verdict ok_65_src);
        let ok_65_flex_src = Printf.sprintf
            "let rec ok_65_flex : ∀%s[0 ≤ %s ∧ _]. () → () = fun () -> ()\n"
            int_vars int_prod in
        assert_equal None (verdict ok_65_flex_src);
        let bad_65_src = Printf.sprintf
            "let rec bad_65 : ∀%s[0 ≤ %s]. () → () = fun () -> assert false\n"
            int_vars int_prod in
        refutes bad_65_src ["the branch ending in assert false is reachable"] ());
    "#663: checker accepts 65x65 integer product in an Int_sort datatype field" >:: (fun () ->
        let _, _, int_vars, int_prod = TestFixtures.make_prod_source "n" "m" 65 in
        let cast_65_src = Printf.sprintf {|
datatype Box : int
datatype Eq : type * type
datacons Refl : ∀a. Eq (a, a)
let rec cast : ∀a, %s. Eq (a, Box (%s)) → a → Box (%s) = function Refl -> fun x -> x
|} int_vars int_prod int_prod in
        Checker.check_program (annotated cast_65_src);
        assert_equal None (verdict cast_65_src));
    "#766: a polymorphic call keeps its 65x65 integer witness factored" >:: (fun () ->
        let _, _, vars, prod = TestFixtures.make_prod_source "n" "m" 65 in
        let source pre = Printf.sprintf {|
external let need : ∀k[0 ≤ k]. Integer k → () = "fun _ -> ()"
let rec call : ∀%s%s. Integer (%s) → () = fun x -> need x
|} vars pre prod in
        let valid = source ("[0 ≤ " ^ prod ^ "]") in
        let lines = solver_log_lines (fun () -> Checker.check_program (annotated valid)) in
        assert_bool "solver received a product of sums"
          (List.exists (fun line -> contains line "(* (+ ") lines);
        assert_equal None (verdict valid);
        refutes_annotated (source "") "requirement of need" ());
    "#766: a polymorphic result binds a 65x65 integer product" >:: (fun () ->
        let _, _, vars, prod = TestFixtures.make_prod_source "n" "m" 65 in
        let source = Printf.sprintf {|
datatype Box : int
datacons Box : ∀k. Box k
external let mk : ∀k. () → Box k = "fun () -> Box"
let rec build : ∀%s. () → Box (%s) = fun () -> mk ()
|} vars prod in
        Checker.check_program (annotated source);
        assert_equal None (verdict source));
    "#766: an integer witness cannot depend on itself" >::
      refutes_annotated {|
external let impossible : ∀k[k = k * k + 1]. () → () = "fun _ -> ()"
let rec call : () → () = fun () -> impossible ()
|} "requirement of impossible";
    "#766: a fractional product cannot witness an integer index" >:: (fun () ->
        let open NumDefs in
        let n = VNam (Int_sort, "n") and k = VNam (Int_sort, "k") in
        let half_square = Mul [Lin (1, 2, n); Checker.lin n] in
        let eq = a_num (Eq (half_square, Checker.lin k, dummy_loc)) in
        let ctx = {Checker.item = "half"; arm = None} in
        let goal = Checker.all [n] (Checker.ex [k] (Checker.leaves ctx "half square" [eq])) in
        match Checker.check_items ["half", goal] with
        | () -> assert_failure "the checker accepted half an odd square"
        | exception Checker.Rejected {refuted; msg; _} ->
          assert_bool msg (refuted && contains msg "half square"));
    "#766: repeated squaring of one keeps a constant witness" >:: (fun () ->
        let open NumDefs in
        let k i = VId (Int_sort, i) in
        let eq i t = Checker.mk_leaf (a_num (Eq (Checker.lin (k i), t, dummy_loc))) in
        let squares = List.init 8 (fun i ->
            let x = Checker.lin (k i) in eq (i + 1) (Mul [x; x])) in
        let _, sb, _ = Checker.one_point (vars_of_list (List.init 9 k))
            (eq 0 (Cst (1, 1)) :: squares) in
        assert_equal (Alien (Num_term (Cst (1, 1)))) (fst (VarMap.find (k 8) sb)));
    "#766: reverse dependencies keep composed witnesses compact" >:: (fun () ->
        let open NumDefs in
        let k i = VId (Int_sort, i) in
        let eq i t = Checker.mk_leaf (a_num (Eq (Checker.lin (k i), t, dummy_loc))) in
        let chain = List.init 7 (fun i ->
            let x = k (i + 1) in
            let one = Add [Checker.lin x; Lin (-1, 1, x); Cst (1, 1)] in
            eq i (Mul [one; one])) in
        let _, sb, _ = Checker.one_point (vars_of_list (List.init 8 k))
            (chain @ [eq 7 (Cst (1, 1))]) in
        assert_equal (Alien (Num_term (Cst (1, 1)))) (fst (VarMap.find (k 0) sb)));
    oversized_product_tests;
    "#663: Smt structural printer keeps factored integer products and exact fractional scaling" >:: (fun () ->
        let n_vars, m_vars, prod65 = TestFixtures.make_int_prod_term "n" "m" 65 in
        let expected_prod65 =
          Printf.sprintf "(* (+ %s) (+ %s))"
            (String.concat " " (List.map Smt.var_sym n_vars))
            (String.concat " " (List.map Smt.var_sym m_vars)) in
        (* 1. Smt.compared and Smt.integer_term emit the complete factored product. *)
        let smt_leq = Smt.num_atom (NumDefs.Leq (NumDefs.Cst (0, 1), prod65, dummy_loc)) in
        assert_equal ~printer:Fun.id (Printf.sprintf "(<= 0 %s)" expected_prod65) smt_leq;
        let box_c = CNam "Box" in
        let box_smt = Smt.with_types [box_c, [Int_sort]] (fun () ->
            Smt.typ (TCons (box_c, [Alien (Num_term prod65)]))) in
        assert_equal ~printer:Fun.id (Printf.sprintf "(|T_Box/1| %s)" expected_prod65) box_smt;
        let smt_opti = Smt.num_atom (NumDefs.Opti (prod65, NumDefs.Cst (0, 1), dummy_loc)) in
        assert_equal ~printer:Fun.id
          (Printf.sprintf "(and (<= %s 0) (<= 0 0) (or (= %s 0) (= 0 0)))"
             expected_prod65 expected_prod65)
          smt_opti;
        let n = VNam (Int_sort, "n") and m = VNam (Int_sort, "m")
        and k = VNam (Int_sort, "k") and x = VNam (Num_sort, "x") in
        let half_even = NumDefs.Mul [NumDefs.Cst (1, 2);
                                     NumDefs.Add [NumDefs.Lin (2, 1, n); NumDefs.Lin (2, 1, m)]] in
        let half_even_smt = Smt.with_types [box_c, [Int_sort]] (fun () ->
            Smt.typ (TCons (box_c, [Alien (Num_term half_even)]))) in
        assert_equal ~printer:Fun.id "(|T_Box/1| (+ |i_m| |i_n|))" half_even_smt;
        let assert_non_int label t =
          match Smt.with_types [box_c, [Int_sort]] (fun () ->
              Smt.typ (TCons (box_c, [Alien (Num_term t)]))) with
          | s -> assert_failure (label ^ ": expected non-integer rejection, got " ^ s)
          | exception Defs.Report_toplevel (msg, _) ->
            assert_bool (label ^ ": unexpected message: " ^ msg)
              (contains msg "non-integer term") in
        assert_non_int "half of integer" (NumDefs.Mul [NumDefs.Cst (1, 2); NumDefs.Lin (1, 1, n)]);
        assert_non_int "rational variable product"
          (NumDefs.Mul [NumDefs.Lin (1, 1, x); NumDefs.Lin (1, 1, n)]);
        (* 2. Fractional-coefficient controls preserve exact scaling across every
              operand of a comparison, including when only one side is fractional. *)
        let frac_prod = NumDefs.Mul [NumDefs.Lin (1, 2, n); NumDefs.Lin (1, 3, m)] in
        let smt_frac_eq = Smt.num_atom (NumDefs.Eq (frac_prod, NumDefs.Lin (1, 1, k), dummy_loc)) in
        assert_equal ~printer:Fun.id "(= (* |i_m| |i_n|) (* 6 |i_k|))" smt_frac_eq;
        let int_prod_small = NumDefs.Mul [NumDefs.Lin (1, 1, n); NumDefs.Lin (1, 1, m)] in
        let smt_half_leq = Smt.num_atom
            (NumDefs.Leq (NumDefs.Cst (1, 2), int_prod_small, dummy_loc)) in
        assert_equal ~printer:Fun.id "(<= 1 (* 2 |i_m| |i_n|))" smt_half_leq;
        let saved_int_mode = !Smt.int_mode in
        Fun.protect ~finally:(fun () -> Smt.int_mode := saved_int_mode) (fun () ->
            Smt.int_mode := true;
            let smt_leq_int = Smt.num_atom (NumDefs.Leq (NumDefs.Cst (0, 1), prod65, dummy_loc)) in
            assert_equal ~printer:Fun.id (Printf.sprintf "(<= 0 %s)" expected_prod65) smt_leq_int;
            let smt_frac_int = Smt.num_atom (NumDefs.Eq (frac_prod, NumDefs.Lin (1, 1, k), dummy_loc)) in
            assert_equal ~printer:Fun.id "(= (* |i_m| |i_n|) (* 6 |i_k|))" smt_frac_int);
        (* 3. NumDefs.integer_summands and Smt.integral agree without expanding
              oversized integral products while keeping exact checks for fractions. *)
        assert_bool "prod65 satisfies integer_summands" (NumDefs.integer_summands prod65);
        assert_bool "prod65 is Smt.integral" (Smt.integral prod65);
        assert_bool "half_even is not integer_summands" (not (NumDefs.integer_summands half_even));
        assert_bool "half_even is Smt.integral" (Smt.integral half_even);
        assert_bool "half of n is not Smt.integral"
          (not (Smt.integral (NumDefs.Mul [NumDefs.Cst (1, 2); NumDefs.Lin (1, 1, n)])));
        assert_bool "non-unit denominator 4/2 fails integer_summands"
          (not (NumDefs.integer_summands (NumDefs.Cst (4, 2))));
        assert_bool "negative denominator 1/-1 fails integer_summands"
          (not (NumDefs.integer_summands (NumDefs.Cst (1, -1))));
        assert_bool "Num_sort zero coefficient fails integer_summands"
          (not (NumDefs.integer_summands (NumDefs.Lin (0, 1, x))));
        (* 4. Structural printer handles min_int, zero coefficients, and empty Add/Mul
              without overflow, and a fixed assignment distinguishes Mul [] = 1 from 0. *)
        let edge_term = NumDefs.Mul [
            NumDefs.Add [NumDefs.Cst (min_int, 1); NumDefs.Lin (min_int, 1, n);
                         NumDefs.Lin (0, 1, m); NumDefs.Add []];
            NumDefs.Mul [];
          ] in
        let edge_eq_zero = Smt.num_atom (NumDefs.Eq (edge_term, NumDefs.Cst (0, 1), dummy_loc)) in
        let edge_eq_min = Smt.num_atom (NumDefs.Eq (edge_term, NumDefs.Cst (min_int, 1), dummy_loc)) in
        let solver = Smt.start !Checker.solver_command
            ~rlimit:!Checker.rlimit ~timeout_ms:!Checker.timeout_ms in
        Fun.protect ~finally:(fun () -> Smt.close solver) (fun () ->
            Smt.declare_const solver n;
            Smt.declare_const solver m;
            let check_under n_val eq_atom =
              Smt.push solver;
              Smt.assert_ solver (Printf.sprintf "(= |i_n| %s)" n_val);
              Smt.assert_ solver eq_atom;
              let ans = Smt.check solver in
              Smt.pop solver;
              ans in
            assert_equal Smt.Sat (check_under "(- 1)" edge_eq_zero);
            assert_equal Smt.Unsat (check_under "0" edge_eq_zero);
            assert_equal Smt.Sat (check_under "0" edge_eq_min)));
    "#592: checker refutes duplicate IValConstr items and isolates candidates" >:: (fun () ->
        let ty = ITypConstr (None, CNam "T", [], None, dummy_loc) in
        let k line =
          IValConstr (None, CNam "K", [], [], [], CNam "T", [], Written,
                      TestFixtures.fixture_loc line) in
        let refused run =
          match run () with
          | () -> assert_failure "checker accepted a second K"
          | exception Checker.Rejected {refuted = true; msg; loc} ->
            assert_equal ~printer:Fun.id ("Checker: [refuted] " ^ TestFixtures.duplicate_k) msg;
            assert_equal (TestFixtures.fixture_loc 4) loc in
        refused (fun () -> Checker.check_program [ty; k 2; k 4]);
        Checker.with_session (fun session ->
            Checker.commit_items session [ty];
            Checker.check_candidate session [k 2];
            Checker.check_candidate session [k 2];
            Checker.commit_items session [k 2];
            refused (fun () -> Checker.check_candidate session [k 4]);
            refused (fun () -> Checker.commit_items session [k 4])));
    "#763: checker refutes constructors on Bool and indexed Array" >:: (fun () ->
        let loc = TestFixtures.fixture_loc 2 in
        let array = CNam "Array" in
        let ty = ITypConstr (None, array, [Type_sort; Int_sort], None, dummy_loc) in
        let refuse name parent args prefix =
          let item = IValConstr (None, CNam name, [], [], [], parent, args, Written, loc) in
          let items = prefix @ [item] in
          let refused run =
            match run () with
            | () -> assert_failure ("checker accepted " ^ name)
            | exception Checker.Rejected {refuted = true; msg; loc = at} ->
              assert_equal loc at;
              assert_equal ~printer:Fun.id
                (Printf.sprintf "Checker: [refuted] Cannot declare constructor %s: %s is a built-in type"
                   name (cns_str parent)) msg in
          refused (fun () -> Checker.check_program items);
          refused (fun () -> Checker.with_session ~declarations:items ignore);
          Checker.with_session (fun session ->
              Checker.commit_items session prefix;
              refused (fun () -> Checker.check_candidate session [item]);
              refused (fun () -> Checker.commit_items session [item])) in
        refuse "Light" booltype [] [];
        refuse "Empty" array [TCons (booltype, []); Alien (Num_term (NumDefs.Cst (0, 1)))] [ty]);
    "#660: checker refutes duplicate and built-in type items and isolates candidates" >:: (fun () ->
        let ty line =
          ITypConstr (None, CNam "A", [], None, TestFixtures.fixture_loc line) in
        let prim line =
          IPrimTyp (None, CNam "A", [], "int", TestFixtures.fixture_loc line) in
        let refused expected_msg expected_line run =
          match run () with
          | () -> assert_failure "checker accepted an invalid type declaration"
          | exception Checker.Rejected {refuted = true; msg; loc} ->
            assert_equal ~printer:Fun.id ("Checker: [refuted] " ^ expected_msg) msg;
            assert_equal (TestFixtures.fixture_loc expected_line) loc in
        refused TestFixtures.duplicate_a 4 (fun () -> Checker.check_program [ty 2; ty 4]);
        refused TestFixtures.duplicate_a 4 (fun () -> Checker.check_program [ty 2; prim 4]);
        refused TestFixtures.duplicate_a 4 (fun () ->
            Checker.check_program [
              ITypConstr (None, CNam "A", [], None, TestFixtures.fixture_loc 2);
              IPrimVal (None, "x", ([], [], TCons (CNam "A", [TCons (booltype, [])])),
                        Aux.Right "x", dummy_loc);
              ITypConstr (None, CNam "A", [Type_sort], None, TestFixtures.fixture_loc 4);
            ]);
        refused "Cannot declare type Bool: Bool is a built-in type" 2 (fun () ->
            Checker.check_program [ITypConstr (None, CNam "Bool", [], None, TestFixtures.fixture_loc 2)]);
        refused "Cannot declare type Array: Array is a built-in type" 2 (fun () ->
            Checker.check_program [IPrimTyp (None, CNam "Array", [Type_sort], "'a array",
                                             TestFixtures.fixture_loc 2)]);
        Checker.check_program [
          ITypConstr (None, CNam "Array", [Type_sort; Int_sort], None, dummy_loc);
          IValConstr (None, CNam "K", [], [], [], CNam "A", [], Written, dummy_loc);
          ITypConstr (None, CNam "A", [], None, dummy_loc);
        ];
        Checker.with_session (fun session ->
            Checker.check_candidate session [ty 2];
            Checker.check_candidate session [ty 2];
            Checker.commit_items session [ty 2];
            refused TestFixtures.duplicate_a 4 (fun () -> Checker.check_candidate session [ty 4]);
            refused TestFixtures.duplicate_a 4 (fun () -> Checker.commit_items session [prim 4])));
    "#764: an external scheme sort mismatch points to the offending equality" >::
      refutes_scheme_equality (fun loc scheme ->
          [IPrimVal (None, "x", scheme, Aux.Right "x", loc)]);
    "#764: a local let rec sort mismatch points to the offending equality" >::
      refutes_scheme_equality (fun loc scheme ->
          let body = mk_inferred_letrec ~loc "y" scheme
              (Cons (CNam "True", [], loc)) (Var ("y", loc)) in
          mk_outer_letrec "x" ([], [], TCons (booltype, [])) body);
    "#540: checker refuses programmatic IValConstr named Tuple" >:: (fun () ->
        let lc = dummy_loc in
        let prog = [
          ITypConstr (None, CNam "T", [], None, lc);
          IValConstr (None, CNam "Tuple", [], [], [], CNam "T", [], Written, lc);
        ] in
        match Checker.check_program prog with
        | () -> assert_failure "expected Checker.check_program to refuse Tuple constructor"
        | exception Checker.Rejected { refuted = true; msg; _ } ->
          assert_bool ("expected Tuple refusal message, got: " ^ msg)
            (Aux.contains msg
               "Cannot declare constructor Tuple: Tuple is the built-in tuple constructor")
        | exception Checker.Rejected { refuted = false; msg; _ } ->
          assert_failure ("expected refuted, got undecided: " ^ msg));
  ]
