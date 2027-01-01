(** Fills typed holes and compares the outcome with their reports (#1100).

    A hole's report says what may stand in its place. Most programs here have
    one hole. The test infers the program with the hole, then with each of
    {!fillings} and {!scoped_fillings} in its place, and looks for three
    disagreements:
    - {!Admits}: the report admits a filling that inference refuses, so it
      lost a requirement;
    - {!Excludes}: the report excludes a filling that inference accepts, so
      it states too much;
    - {!Refuses_needlessly}: the hole has no report although inference
      accepts every filling.

    Inference may also stop without having found the filling wrong. {!fill}
    keeps that outcome apart, and it never makes a disagreement.

    A filling such as [u + 1] can suit some inputs of the definition and not
    others (#1252). So a report is wrong to exclude a filling only if they
    disagree at an input that satisfies the report's [given] line and that the
    inferred type of the filled definition allows, and only if the checker
    accepts that type. If the two share no input, the report shows a wrong type
    for a parameter, and it counts as wrong when the filling fits it nowhere. A
    report is wrong to admit a filling only if it does so at every input, or if
    inference also refuses the filling at single inputs that the report admits.
    Where the report says that its requirements are incomplete (#1242), it is
    wrong only if inference refuses the filling with dead code allowed too.
    A filling can also use a parameter of a [let rec] around the hole. The type
    that inference gives that function with the filling says which arguments it
    takes (#1335). The test does not know this for a [fun] or a [let] inside the
    definition, so there it misses some wrong reports.

    {!named}, {!families}, {!costly_families} and {!caller_families} list the
    known disagreements by cause. A case fails when a program disagrees and its entry does not say so, and when an
    entry's program no longer disagrees that way. A fix therefore removes the
    entries it closes. Each family also pins the {!mark} of every program it
    draws, so a fix cannot close a gap by refusing holes that had a correct
    report.

    The test covers a [?] that stands for an expression, and the case split
    [match True with ?] in its place (#1171). To fill the split is to put the
    same filling in both of its arms. The constructors [True] and [False] state
    no facts, so the split and each arm must report what the expression hole
    reports. {!judge_arms} fills a split whose arms do state facts, one arm at a
    time, and compares each arm with its own report (#1207).

    A refused split still promises its arms (#1206), which
    {!check_refused_arms} checks, and its replacement, which
    {!check_replacement} applies. An arm that the report calls dead must
    not be one that a filling makes reachable.

    A wide sweep draws more programs than the fixed run. {!conclude} says how
    its last line and exit status tell a full sweep from one that stopped. With
    {!second_pass_variable}, it tries {!further_fillings} on each report that
    {!judge} finds no fault with, and {!judge_again} refutes some of those. A
    program that takes that pass too long is {!Undecided}.

    Each program of {!beside_families} has a second hole (#1528). {!judge_beside}
    fills both and judges the report on one of them, by a rule that it states.

    The test leaves out guard holes, whose reports have no goal to fill. It asks
    the checker only about a filling that a report excludes. A lost requirement
    that every filling meets goes unseen, except in {!caller_families}, where the
    integers that the callers pass are tried too (#1436). *)

open OUnit

(* A [let rec] takes only a value on its right, and a number is not one, so
   the integer fillings are names. *)
let prelude = {|datatype Two : type
datacons Two : ∀a. a * a ⟶ Two a
external let positive : ∀n[0 ≤ n]. Integer n → Bool = "fun _ -> true"
external let below : ∀m, n[m ≤ n]. Integer m → Integer n → Bool = "fun _ _ -> true"
external let neg : ∀n. Integer n → Integer (-n) = "fun x -> -x"
external let id : ∀a. a → a = "fun x -> x"
datatype Plain : int
datacons Any : ∀n. Integer n ⟶ Plain n
datacons None : ∀n. Plain n
datatype Signed : int
datacons Natural : ∀n[0 ≤ n]. Integer n ⟶ Signed n
datacons Negative : ∀n[n ≤ -1]. Signed n
datatype Pack
datacons Packed : ∀n. Integer n ⟶ Pack
datatype Cell : num
datacons Cell : ∀n. Integer n ⟶ Cell n
external let signed : ∀n. Integer n → Signed n = "fun x -> x"
external let content : ∀n. Cell n → Integer n = "fun x -> x"
datatype Tag : type
datacons TBool : Tag Bool
datacons TInt : Tag Int
external let minus : Integer (-1) = "-1"
external let zero : Integer 0 = "0"
external let four : Integer 4 = "4"
|}

(* The fillings that use no variable: each one's name in the lists below, its
   source and its type. *)
let fillings =
  let open Terms in
  let bool = TCons (CNam "Bool", []) in
  let integer n = TCons (CNam "Integer", [num (NumDefs.Cst (n, 1))]) in
  let a = TVar (Defs.VNam (Defs.Type_sort, "filling")) in
  ["bool", "True", bool;
   "-1", "minus", integer (-1);
   "0", "zero", integer 0;
   "4", "four", integer 4;
   "pair", "(1, True)", TCons (CNam "Tuple", [integer 1; bool]);
   "fun", "(fun z -> z)", Fun (a, a)]

let integers = ["-1"; "0"; "4"]

let sp = Printf.sprintf

type outcome =
  | Accepted
  | Mismatch
  | Out_of_range
  (** No numeric answer. This blames the filling only when inference accepts
      another integer in its place. *)
  | Gave_up
  (** Inference stopped without an answer, so the program may still be right. *)

let is_timeout = function
  | Defs.Attempt_timeout | Fun.Finally_raised Defs.Attempt_timeout -> true
  | _ -> false

(* The limits on the processor time of inference, which grows with the load of the
   box. The slowest programs of the suite need 18 s on [mac-studio]. A program that
   reaches the first limit has a second attempt. *)
let first_seconds = 30 and second_seconds = 120

(* A sweep draws programs that inference does not finish, so each has one short
   attempt. *)
let sweep_seconds = 10

(* A program that reaches both limits fails the case, whatever mark the case
   expects. [attempt] is {!InvarGenT.with_attempt_timeout} except in a test. *)
let with_second_attempt ?(attempt = InvarGenT.with_attempt_timeout) source work =
  try attempt first_seconds work with exn when is_timeout exn ->
  try attempt second_seconds work with exn when is_timeout exn ->
    assert_failure (Printf.sprintf
      "inference ran out of time twice, after %d s and %d s of processor time, on\n%s"
      first_seconds second_seconds source)

(* How {!infer_types} limits its work. The judges call it at many depths, so an
   argument would pass through all of them. *)
let limited_time = ref with_second_attempt

let with_limited_time limit f =
  let saved = !limited_time in
  limited_time := limit;
  Fun.protect ~finally:(fun () -> limited_time := saved) f

(* In a sweep, {!Defs.Attempt_timeout} reaches the judge, which gives the program
   a mark or a count of its own. *)
let in_sweep f =
  with_limited_time (fun ?(attempt = InvarGenT.with_attempt_timeout) _ work ->
      attempt sweep_seconds work) f

let parse ?(prelude = prelude) source =
  InvarGenT.parse (Lexing.from_string (prelude ^ source ^ "\n"))

(** The types of the program's definitions, and its annotated definitions. *)
let infer_types ?prelude ?(check = false) ?on_holes source =
  (* The reports of an attempt that a second one replaces do not count. *)
  let reports = ref [] in
  let report = Option.map (fun _ rs -> reports := rs :: !reports) on_holes in
  Fun.protect
    ~finally:(fun () ->
        Option.iter (fun on_holes -> List.iter on_holes (List.rev !reports)) on_holes)
    (fun () ->
       !limited_time source (fun () ->
           reports := [];
           Terms.reset_state ();
           Infer.reset_state ();
           Defs.clear_solver_flags ();
           InvarGenT.infer ~check ?on_holes:report (parse ?prelude source)))

let infer ?prelude ?on_holes source = ignore (infer_types ?prelude ?on_holes source)

(* Whether inference refuses the written type, or could not decide about it. *)
let breaks_contract msg =
  if Aux.contains msg " is a contract, and the inferred type needs more:" then Some Mismatch
  else if Aux.contains msg " is a contract, and the check could not decide" then Some Gave_up
  else None

(* {!GuardFillTest} reads failures here too. A message missing here fails the
   case, so that a new reason to refuse a program is classified before it can
   hide a lost requirement or confirm that no guard fits. *)
let outcome_of_failure = function
  | exn when Invargent_search.SearchChecks.is_solver_limit
        (Defs.save_solver_flags ()) exn -> Gave_up
  | Terms.Contradiction
      (Defs.Type_sort, ("Type mismatch" | "Occurs check fail"
                       | "Should not be existential"), _, _) -> Mismatch
  | Terms.Contradiction (_, msg, _, _)
    when msg = Terms.recursive_package_msg -> Mismatch
  | Terms.NoAnswer (Defs.Num_sort, msg, _, _)
    when msg = Invargent_search.NumSort.abduction_failed_msg
      || msg = Infer.different_numbers_msg -> Out_of_range
  (* Inference can say this of any sort. *)
  | Terms.(Contradiction (_, msg, _, _) | NoAnswer (_, msg, _, _))
    when msg = Invargent_search.Problem.reachable_assert_msg -> Out_of_range
  | Terms.Contradiction (Defs.Num_sort, msg, _, _)
    when msg = NumLogic.contradictory_arm_msg
      || String.starts_with ~prefix:"Failed numeric inequality" msg -> Out_of_range
  (* The program with its hole has no such arm, or it is not judged. *)
  | Terms.(Contradiction (_, msg, _, _) | NoAnswer (_, msg, _, _))
    when msg = Terms.unreachable_arm_msg -> Mismatch
  (* The program with its hole keeps the written type, or it is not judged. *)
  | Defs.Report_toplevel (msg, _) when breaks_contract msg <> None ->
    Option.get (breaks_contract msg)
  | Terms.(Contradiction (_, msg, _, _) | NoAnswer (_, msg, _, _))
    when List.mem msg [
        "term abduction failed"; "Quantifier violation";
        "Could not witness satisfiability of numeric precondition";
        "Quantifier violation (numeric equation)";
        "Recursive call leaves the guard domain";
        NumLogic.discarded_arm_msg; Infer.clash_msg; Infer.different_numbers_msg] ->
    Gave_up
  | Defs.Attempt_timeout | Fun.Finally_raised Defs.Attempt_timeout -> Gave_up
  (* No alternative of a [let] fits, and inference does not say why. *)
  | Defs.Report_toplevel ("No valid disjunct, check existential type use", _) -> Gave_up
  | Defs.Report_toplevel (msg, _)
    when String.starts_with ~prefix:"Dead-arm validation " msg -> Gave_up
  | exn -> raise exn

let replace_hole source text =
  match String.split_on_char '?' source with
  | [before; after] -> before ^ text ^ after
  | _ -> invalid_arg ("HoleFillTest.replace_hole: not one hole in " ^ source)

(* In a program of two holes, this stands before the [?] whose report is not
   judged. *)
let other_mark = "(*other*)"

(** What stands in the place of a program's [?]. *)
type site = Expression | Split

let open_site site source = match site with
  | Expression -> source
  | Split -> replace_hole source "(match True with ?)"

let filled ?(declare = "") ?(site = Expression) source filling =
  declare ^ replace_hole source (match site with
      | Expression -> filling
      | Split -> Printf.sprintf "(match True with True -> %s | False -> %s)"
                   filling filling)

(* The outcome, and what {!infer_types} gives when it is [Accepted]. With
   [raise_timeout], reaching the time limit is no outcome. A test can give its
   own [infer]. *)
let infer_filled ?(raise_timeout = false) ?infer ?on_holes program =
  let infer = Option.value infer ~default:(fun program -> infer_types ?on_holes program) in
  match infer program with
  | types -> Accepted, types
  | exception exn when raise_timeout && is_timeout exn -> raise exn
  | exception exn ->
    try outcome_of_failure exn, ([], []) with
    (* {!with_second_attempt} has named the program. *)
    | OUnitTest.OUnit_failure _ as exn -> raise exn
    | exn -> assert_failure (Printf.sprintf "%s\nin %s" (Printexc.to_string exn) program)

let fill ?declare ?site ?on_holes source filling =
  fst (infer_filled ?on_holes (filled ?declare ?site source filling))

(* The integers that {!admits} and {!excluded_by} try for each variable. They
   reach past every number in the programs below. *)
let window = List.init 16 (fun i -> i - 4)

(* For the other variables of a report, {!excluded_by} also tries every value
   that {!scoped_fillings} take in that window. *)
let wide_window = List.init 25 (fun i -> i - 12)

(* The same for the sums of {!further_fillings}, up to [u + v + 4]. *)
let sums_window = List.init 53 (fun i -> i - 26)

let equals v value = Terms.A (Terms.Num_atom (NumDefs.Eq
    (NumDefs.Lin (1, 1, v), NumDefs.Cst (value, 1), Defs.dummy_loc)))

let satisfiable phi = Result.is_ok (Infer.check_conjunction_sat Defs.empty_q phi)

(* A caller can choose any type for [v], so nothing may depend on which. The
   equations of a signature, such as [a = Tag b], do not restrict the choice:
   inference puts [Tag b] for [a] in the type that it shows. *)
let chosen_type v =
  Terms.(Eqty (TVar v, TCons (CNam ("any " ^ Defs.var_str v), []), Defs.dummy_loc))

(* [phi] with any type for each of the variables [types] that it leaves open. *)
let with_open_types ~possible types phi =
  List.fold_left (fun phi v ->
      let phi' = chosen_type v :: phi in
      if possible phi' then phi' else phi) phi types

let on_type = function Terms.Eqty _ -> true | _ -> false
let type_variables vs =
  List.filter (fun v -> Defs.var_sort v = Defs.Type_sort) (Defs.VarSet.elements vs)

(* The variables in the types of the variables in the hole's scope. *)
let scope_variables r = Defs.VarSet.elements (Terms.fvs_typs (List.filter_map (fun b ->
    let vs, _, ty = b.Holes.scheme in
    if b.Holes.local && vs = [] then Some ty else None) r.Holes.bindings))

(* A filling fits when its type [ty] can equal the goal under the facts the
   report states and the facts [phi]. The goal of "any type" is a variable,
   which equals any type.

   Inference refuses a filling that only other inputs would excuse, so a
   conditional requirement must be met wherever its premise can hold (#1101).
   For each such premise, some values of the variables must make it true
   together with every implication of the report. At fixed values an atom is
   true or false, so no premise has to be proved from the others. The types that
   the tried premise and the facts leave open are any types there, so an equation
   of another premise holds only where it follows from them (#1384). Inference
   chooses a type that only the filling has, such as that of [z] in [fun z -> z],
   so that one stays open for a conclusion such as [c = a] (#1524).

   Only [values] are tried. When all the right ones lie outside them, a filling
   is excluded wrongly. If inference accepts that filling, the test fails, so
   the limit cannot hide a lost requirement. *)
let fits ?(values = window) r ty phi =
  match r.Holes.goal with
  | None -> assert_failure "a report without a goal"
  | Some goal ->
    let possible phi =
      satisfiable (Terms.Eqty (goal, ty, Defs.dummy_loc) :: phi @ r.requires @ r.given) in
    let sides = Terms.fvs_formula
        (List.concat_map (fun c -> c.Holes.premise @ c.Holes.conclusion) r.conditional) in
    let variables = List.filter (fun v -> Defs.var_sort v <> Defs.Type_sort)
        (Defs.VarSet.elements sides) in
    let with_open_types phi =
      if not (List.exists (fun c -> List.exists on_type c.Holes.premise) r.conditional) then phi
      else
        let shown = List.fold_left Defs.VarSet.union sides
            [Terms.fvs_typ goal; Terms.fvs_formula (phi @ r.requires @ r.given);
             Defs.vars_of_list (scope_variables r)] in
        with_open_types ~possible (type_variables shown) phi in
    let met point {Holes.premise; conclusion} =
      let holds = List.for_all (fun atom -> possible (atom :: point)) in
      not (holds premise) || holds conclusion in
    let rec has_point phi = function
      | [] -> List.for_all (met phi) r.conditional
      | v :: rest -> List.exists (fun value ->
          let phi = equals v value :: phi in
          possible phi && has_point phi rest) values in
    possible phi && List.for_all (fun {Holes.premise; _} ->
        not (possible (premise @ phi))
        || has_point (with_open_types (premise @ phi)) variables) r.conditional

(* Whether [test] holds for all values of [inputs] that [facts] allow. It gets
   [facts] together with the values. *)
let at_all_inputs ~facts inputs test =
  let rec for_all phi = function
    | [] -> test phi
    | v :: rest -> List.for_all (fun value ->
        let phi = equals v value :: phi in
        not (satisfiable phi) || for_all phi rest) window in
  for_all facts inputs

(* A filling must fit every caller. A report leaves a variable to the callers
   when it is in the type of a variable in the hole's scope and [callers] holds,
   and then the filling must fit at each value that the facts allow. *)
let admits ?(callers = false) r ty =
  let inputs = if not callers then [] else
      List.filter (fun v -> Defs.var_sort v = Defs.Int_sort) (scope_variables r) in
  at_all_inputs ~facts:r.Holes.given inputs (fun phi -> fits r ty phi)

(** {2 Fillings that depend on an input (#1252)} *)

(** A filling, with its type where the variables have the types that the report
    shows. A filling that returns a package has several alternatives, each with
    the facts under which it holds. *)
type filling = {
  label : string;
  text : string;
  alternatives : (Terms.formula * Terms.typ) list;
}

let package =
  {|external let upz : ∀n. Integer n → ∃k[k = max (n, 0)]. Integer k = "fun x -> max x 0"
|}

(* The packages of [root] and [span] have no value for some arguments. That of
   [pk] always has one. *)
let package_functions =
  package ^ {|external let root : ∀n. Integer n → ∃k[0 ≤ k ∧ k ≤ n]. Integer k = "fun x -> x"
external let span : ∀n. Integer n → ∃i, k[n ≤ i ∧ i ≤ k ∧ k ≤ 3]. (Integer i, Integer k) = "fun x -> (x, x)"
external let pk : ∀n. Integer n → ∃k[0 ≤ k]. (Integer n, Integer k) = "fun x -> (x, 0)"
|}

let half =
  {|external let half : ∀n. Integer (2 n) → Integer n = "fun x -> x / 2"
|}

let gate = {|datatype Gate : int
datacons Zero : Gate 0
datacons One : Gate 1
|}

(* The start of the [let rec] whose right side is the hole of [source], and the
   name that it defines. *)
let rec_binding source =
  let hole = String.index source '?' in
  let key = "let rec " in
  let rec last i =
    if i < 0 then None
    else if String.starts_with ~prefix:key (String.sub source i (hole - i)) then Some i
    else last (i - 1) in
  Option.bind (last (hole - 1)) (fun start ->
      let from = start + String.length key in
      let words = List.concat_map (String.split_on_char '(')
          (String.split_on_char ' ' (String.sub source from (hole - from))) in
      if List.mem "in" words || List.mem "fun" words then None
      else Some (start, List.hd words))

(* A [let rec] takes only a value on its right, and [u + 1] is not one. There
   the filling gets a name in front. *)
let filled_in_scope ?site source text = match rec_binding source with
  | None -> filled ?site source text
  | Some (start, _) ->
    let rest = String.sub source start (String.length source - start) in
    sp "%slet filled = %s in %s" (String.sub source 0 start) text (filled ?site rest "filled")

(** Fillings that use one variable in the scope of the hole. Those that need an
    integer are for the variables that can be one. A report of "any type" gets
    fewer, since it says nothing of an index. The function of {!package} is
    called only where a [let] can open what it returns. *)
let scoped_fillings source r =
  let open Terms in
  let integer t = TCons (CNam "Integer", [num t]) in
  let defined = Option.map snd (rec_binding source) in
  let opens = Aux.contains source "= ?"
              && List.exists (fun b -> b.Holes.name = "upz") r.Holes.bindings in
  List.concat_map (fun {Holes.name = v; scheme; local} ->
      let x = Defs.VNam (Defs.Int_sort, "value of " ^ v) in
      let value sign cst = NumDefs.(Add [Lin (sign, 1, x); Cst (cst, 1)]) in
      let bound a b = A (Num_atom (NumDefs.Leq (a, b, Defs.dummy_loc))) in
      let _, _, ty = scheme in
      let alternative facts value =
        Eqty (ty, integer (NumDefs.Lin (1, 1, x)), Defs.dummy_loc) :: facts, integer value in
      let itself = {label = v; text = v; alternatives = [[], ty]} in
      let sum label text sign cst =
        {label; text; alternatives = [alternative [] (value sign cst)]} in
      let next = sum (v ^ "+1") (sp "(%s + 1)" v) 1 1 in
      let integers =
        [next; sum (v ^ "-1") (sp "(%s + -1)" v) 1 (-1);
         sum ("-" ^ v) (sp "(neg %s)" v) (-1) 0; sum ("4-" ^ v) (sp "(four + neg %s)" v) (-1) 4]
        @ if not opens then [] else [
            {label = "max(" ^ v ^ ",0)"; text = sp "(upz %s)" v; alternatives = NumDefs.[
                 alternative [bound (Cst (0, 1)) (value 1 0)] (value 1 0);
                 alternative [bound (value 1 1) (Cst (0, 1))] (Cst (0, 1))]}] in
      match scheme with
      | [], _, _ when local && Some v <> defined ->
        (match ty with
         | Fun _ | TCons (Extype _, _) -> []
         | TVar _ when r.Holes.any_type -> [itself]
         | TCons (CNam "Integer", _) when r.Holes.any_type -> [itself; next]
         | TVar _ | TCons (CNam "Integer", _) -> itself :: integers
         | _ -> [itself])
      | _ -> []) r.Holes.bindings

(** Fillings for the second pass of a wide sweep, which are too many for the
    first: sums over two variables, those that use a variable as a Boolean or
    under a bound and return something else (#1254), and those that apply a
    variable or take it apart (#1267). Each states only some inputs that suit
    it, so it can show that a report excludes too much, and not that one admits
    too much. *)
let further_fillings source r =
  let open Terms in
  let integer t = TCons (CNam "Integer", [num t]) and bool = TCons (CNam "Bool", []) in
  let constant c = NumDefs.Cst (c, 1) in
  let defined = Option.map snd (rec_binding source) in
  let variables = List.filter_map (function
      | {Holes.name; scheme = [], _, ty; local = true} when Some name <> defined -> Some (name, ty)
      | _ -> None) r.Holes.bindings in
  let equal ty ty' = Eqty (ty, ty', Defs.dummy_loc) in
  let filling label text facts ty =
    {label = String.concat "" (String.split_on_char ' ' label); text = "(" ^ text ^ ")";
     alternatives = [facts, ty]} in
  (* A report can show an integer as a Boolean, and the other way round. *)
  let numbers = List.filter_map (fun (v, ty) -> match ty with
      | TVar _ | TCons (CNam ("Integer" | "Bool"), _) ->
        let x = Defs.VNam (Defs.Int_sort, "value of " ^ v) in
        Some (v, x, equal ty (integer (NumDefs.Lin (1, 1, x))))
      | _ -> None) variables in
  let signed (v, x, fact) sign =
    (if sign = 1 then v else "neg " ^ v), [fact], [NumDefs.Lin (sign, 1, x)] in
  let both (v, facts, x) (w, facts', y) = v ^ " + " ^ w, facts @ facts', x @ y in
  let signs = [1; -1] in
  let sums = List.concat_map (fun v -> List.map (signed v) signs) numbers
             @ List.concat_map (fun (v, w) -> List.concat_map (fun s ->
                 List.map (fun t -> both (signed v s) (signed w t)) signs) signs) (Aux.triangle numbers) in
  (* Each one asks something of a variable. The filling returns another value. *)
  let conditions =
    List.map (fun (text, facts, sum) -> sp "positive (%s + -1)" text,
      facts @ [A (Num_atom (NumDefs.Leq (constant 1, NumDefs.Add sum, Defs.dummy_loc)))]) sums
    @ List.map (fun (v, _, _) ->
        sp "(match %s with True -> 0 | False -> 0)" v, [equal (List.assoc v variables) bool])
      numbers in
  (* The first pass has tried most of these alone. So here a few that fit the
     report are enough, and what it excludes comes from the condition. *)
  let values = List.filteri (fun i _ -> i < 3)
      (List.filter (fun (_, ty) -> fits ~values:wide_window r ty [])
         (("True", bool)
          :: List.map (fun c -> string_of_int c, integer (constant c)) [0; 1; -1; 4; -4]
          @ List.map (fun (v, _, _) -> v, List.assoc v variables) numbers)) in
  let parts (v, ty) =
    let part what = TVar (Defs.VNam (Defs.Type_sort, sp "%s of %s" what v)) in
    let apply argument given =
      filling (sp "%s(%s)" v argument) (sp "%s %s" v argument)
        [equal ty (Fun (given, part "result"))] (part "result") in
    let applied = [apply "0" (integer (constant 0)); apply "True" bool] in
    let taken_apart = List.map (fun (label, x) ->
        filling (sp "%s(%s)" label v) (sp "match %s with (x, y) -> %s" v x)
          [equal ty (TCons (tuple, [part "x"; part "y"]))] (part x)) ["first", "x"; "second", "y"] in
    match ty with
    | TVar _ -> applied @ taken_apart
    | Fun _ -> applied
    | TCons (c, [_; _]) when c = tuple -> taken_apart
    | _ -> [] in
  List.concat_map parts variables
  @ List.concat_map (fun (text, facts, sum) -> List.map (fun c ->
      filling (sp "%s+%d" text c) (sp "%s + %d" text c) facts
        (integer NumDefs.(Add (constant c :: sum)))) [-4; -1; 1; 4]) sums
  @ List.concat_map (fun (condition, facts) -> List.map (fun (value, ty) ->
      let text = sp "let _ = %s in %s" condition value in filling text text facts ty)
      values) conditions

let split_inputs vs =
  let types, indices = List.partition (fun v -> Defs.var_sort v = Defs.Type_sort) vs in
  types, List.filter (fun v ->
      List.mem (Defs.var_sort v) Defs.[Int_sort; Num_sort]) indices

(* The choices of the callers for the variables [types], each with [facts]. In
   the first they are any types. A condition of the report can name a type, as in
   [a = Bool ⟹ 0 ≤ n], and then the callers can also choose that one, together
   with those that other conditions name. What this leaves open is again any
   type (#1384). *)
let type_choices r types facts =
  let named = List.fold_left (fun found {Holes.premise; _} ->
      match List.filter on_type premise with
      | [] -> found
      | equations when List.exists (List.equal Terms.eq_atom equations) found -> found
      | equations -> equations :: found) [] r.Holes.conditional in
  let together = List.fold_left (fun choices equations ->
      choices @ List.map ((@) equations) choices) [[]] named in
  (List.map chosen_type types @ facts)
  :: List.map (fun equations ->
      with_open_types ~possible:satisfiable types (equations @ facts)) (List.tl together)

(* Whether the filling fits the report at every input that satisfies its [given]
   line. Then a report whose filling inference refuses has lost a requirement.
   A filling that fits only some inputs proves nothing, since inference can fail
   to restrict the definition to those. *)
let admits_at_all_inputs r {alternatives; _} =
  let types, inputs = split_inputs (scope_variables r) in
  let some_input = ref false in
  List.for_all (fun (facts, ty) ->
      List.for_all (fun facts -> at_all_inputs ~facts inputs (fun phi ->
          not (satisfiable phi)
          || (some_input := true; fits ~values:wide_window r ty phi)))
        (type_choices r types (facts @ r.Holes.given))) alternatives
  && !some_input

(* The body of the program's last definition, and whether its type is written. *)
let last_definition source = match List.rev (parse source) with
  | Terms.(LetVal (_, _, body, scheme, _) | LetRecVal (_, _, body, scheme, _, _)) :: _ ->
    body, scheme <> None
  | _ -> assert_failure ("no definition ends " ^ source)

(* The names in [body] whose types can depend on what one of [names] stands for.
   It follows the code from each definition to its uses. A call with such an
   argument counts for the parameters of all local functions, since nothing here
   tells which of them it calls. What a package or a constructor of a datatype
   holds has an index of its own, which {!Holes.given} relates to the others, so
   the code is not followed there. *)
let reached_from names body =
  let reached = ref names and packing = ref ["upz"; "root"; "span"; "pk"] in
  let add more = reached := List.sort_uniq compare (more @ !reached) in
  let within visit e = ignore (Terms.map_subexprs (fun e -> visit e; e) e) in
  let packs e =
    let found = ref false in
    let rec visit = function
      | Terms.Var (x, _) -> if List.mem x !packing then found := true
      | Terms.ExLam _ -> found := true
      | e -> within visit e in
    visit e;
    !found in
  let mentions e =
    let found = ref false in
    let rec visit = function
      | Terms.Var (x, _) -> if List.mem x !reached then found := true
      | Terms.App (f, _, _) when packs f -> ()
      | e -> within visit e in
    visit e;
    !found in
  let rec whole vs = function
    | Terms.PCons (c, ps, _) when c <> Terms.tuple -> ignore ps; vs
    | Terms.PCons (_, ps, _) -> List.fold_left whole vs ps
    | p -> Terms.pat_vars vs p in
  let bound clauses = List.fold_left (fun vs (p, _, _) -> whole vs p) [] clauses in
  let own = ref [] in
  let rec functions e = match e with
    | Terms.(App ((Lam (_, clauses, _) | ExLam (_, clauses, _)), arg, _)) ->
      functions arg;
      List.iter (fun (_, _, body) -> functions body) clauses
    | Terms.(Lam (_, clauses, _) | ExLam (_, clauses, _)) ->
      own := bound clauses @ !own;
      within functions e
    | _ -> within functions e in
  let rec inner = function Terms.(Lam (_, [PVar _, [], body], _)) -> inner body | e -> e in
  functions (inner body);
  let rec visit e =
    (match e with
     | Terms.Letin (_, p, e, _, _) ->
       if mentions e then add (whole [] p);
       (match p, e with
        | Terms.PVar (x, _), Terms.(Lam _ | ExLam _) when packs e -> packing := x :: !packing
        | _ -> ())
     | Terms.Letrec (_, _, x, e, _, _) ->
       if mentions e then add [x];
       if packs e then packing := x :: !packing
     | Terms.(App ((Lam (_, clauses, _) | ExLam (_, clauses, _)), arg, _)) ->
       if mentions arg then add (bound clauses)
     | Terms.App (_, arg, _) -> if mentions arg then add !own
     | _ -> ());
    within visit e in
  let rec close () =
    let before = !reached in
    visit body;
    packing := List.sort_uniq compare !packing;
    if !reached <> before then close () in
  add [];
  close ();
  !reached

(* The names that a definition with this [body] binds, with repetitions. *)
let bound_names body =
  let bound = ref [] in
  let rec visit e =
    (match e with
     | Terms.(Lam (_, clauses, _) | ExLam (_, clauses, _)) ->
       List.iter (fun (p, _, _) -> bound := Terms.pat_vars !bound p) clauses
     | Terms.Letin (_, p, _, _, _) -> bound := Terms.pat_vars !bound p
     | Terms.Letrec (_, _, x, _, _, _) -> bound := x :: !bound
     | _ -> ());
    Terms.map_subexprs visit e in
  ignore (visit body);
  !bound

(* The parameters of a definition with this [body], in order. A parameter whose
   name the definition binds again is [None], since the report may show the
   other variable. *)
let parameters body =
  let bound = bound_names body in
  let rec leading = function
    | Terms.(Lam (_, [PVar (v, _), [], body], _)) ->
      (if List.length (List.filter ((=) v) bound) = 1 then Some v else None) :: leading body
    | _ -> [] in
  leading body

(* The {!parameters} of a definition of the type [ty], and those of the
   functions that its result shows, such as [k] in [((fun k -> ?), True)]
   (#1267), each with its type in [ty]. A function that does not hold the hole is
   left out, since the report does not show its parameters. *)
let parameter_types body ty =
  let bound = bound_names body in
  let rec visit local e ty = match e, ty with
    | Terms.(Lam (_, [PVar (v, _), [], body], _), Fun (a, b)) when Terms.expr_holes body <> [] ->
      ((if List.length (List.filter ((=) v) bound) = 1 then Some v else None), a)
      :: visit local body b
    | Terms.(Letin (_, PVar (h, _), e, rest, _) | Letrec (_, _, h, e, rest, _)), _ ->
      visit ((h, visit local e) :: local) rest ty
    | Terms.Letin (_, _, _, rest, _), _ -> visit local rest ty
    | Terms.(Cons (c, es, _), TCons (c', tys))
      when c = Terms.tuple && c' = c && List.length es = List.length tys ->
      List.concat (List.map2 (visit local) es tys)
    | Terms.Var (h, _), _ when List.length (List.filter ((=) h) bound) = 1 ->
      (match List.assoc_opt h local with Some follow -> follow ty | None -> [])
    | _ -> [] in
  visit [] body ty

(* The equations between the types that the report shows for the parameters and
   the types in [taken], which {!parameter_types} gives. *)
let same_parameters r taken =
  List.concat_map (fun (v, ty) -> List.filter_map (function
      | {Holes.name; scheme = [], _, shown; local = true} when Some name = v ->
        Some (Terms.Eqty (shown, ty, Defs.dummy_loc))
      | _ -> None) r.Holes.bindings) taken

(* The definitions of the [let rec]s around the hole of [body], each with its
   name, from the innermost out. *)
let around_hole body =
  let found = ref [] in
  let rec visit e =
    (match e with
     | Terms.Letrec (_, _, x, e, _, _) when Terms.expr_holes e <> [] -> found := (x, e) :: !found
     | _ -> ());
    Terms.map_subexprs visit e in
  ignore (visit body);
  !found

(* [Terms.map_subexprs] takes no annotated expression. *)
let subexpressions : Terms.texpr -> Terms.texpr list = function
  | Var _ | String _ | AssertFalse _ | Hole _ -> []
  | Arith (op, _) -> Terms.arith_operands op
  | RuntimeFailure (a, _) -> [a]
  | App (a, b, _) | Letrec (_, _, _, a, b, _) | Letin (_, _, a, b, _) -> [a; b]
  | AssertLeq (a, b, c, _) | AssertEqty (a, b, c, _) -> [a; b; c]
  | Cons (_, args, _) -> args
  | Lam (_, clauses, _) | ExLam (_, clauses, _) ->
    List.concat_map (fun (_, guards, body) ->
        Terms.guard_operands guards @ [body]) clauses

(* The {!around_hole} functions of [body], each definition with the type that
   inference gives it in the [annotated] program with the filling (#1335). A
   function whose name [body] binds twice is left out. *)
let local_functions body annotated =
  let bound = bound_names body in
  let schemes = ref [] in
  let rec visit e =
    (match e with
     | Terms.Letrec (_, (scheme, _, _), x, _, _, _) -> schemes := (x, scheme) :: !schemes
     | _ -> ());
    List.iter visit (subexpressions e) in
  (match List.rev annotated with
   | Terms.(ILetVal (_, _, e, _, _, _, _, _) | ILetRecVal (_, _, e, _, _, _, _, _)) :: _ -> visit e
   | _ -> assert_failure "no definition ends the annotated program");
  List.filter_map (fun (x, e) ->
      if List.length (List.filter ((=) x) bound) > 1 then None
      else Some (e, List.assoc x !schemes)) (around_hole body)

(* Those of [inputs] whose value can change whether a filling of the type [ty]
   fits where [facts] hold. The others only make [facts] true or false, and
   trying 16 values of each took minutes for one report (#1436). A variable has a
   part when [facts] relate it, directly or through others, to one that the
   report's requirements or its goal mention. The goal has no part itself when it
   is a variable that nothing else mentions, since any type equals that. *)
let deciding_inputs r ~facts ty inputs =
  let sides = List.concat_map (fun c -> c.Holes.premise @ c.Holes.conclusion) r.Holes.conditional in
  let asked = Terms.fvs_formula (r.Holes.requires @ sides) in
  let related = facts @ r.Holes.given in
  let open Defs in
  let goal = match r.Holes.goal with
    | Some (Terms.TVar v)
      when not (VarSet.mem v (VarSet.union asked
                                (VarSet.union (Terms.fvs_formula related) (Terms.fvs_typ ty)))) ->
      VarSet.empty
    | Some goal -> VarSet.union (Terms.fvs_typ goal) (Terms.fvs_typ ty)
    | None -> assert_failure "a report without a goal" in
  let rec close vs =
    let more = List.fold_left (fun vs atom ->
        let own = Terms.fvs_atom atom in
        if VarSet.disjoint own vs then vs else VarSet.union own vs) vs related in
    if VarSet.equal more vs then vs else close more in
  let part = close (VarSet.union asked goal) in
  List.filter (fun v -> VarSet.mem v part) inputs

(* Whether the filling breaks the report at some input that satisfies its [given]
   line and that the type of the filled definition allows. That type can ask more
   of the {!parameter_types} than the report's program does. The same goes for the
   {!local_functions} around the hole. The calls of such a function choose its
   parameters, and each call can choose others.

   Nothing is known of the variables that are bound in another way. With [callers]
   their callers choose them, and without it some value of theirs may make the
   filling fit.

   The report can also show a parameter with an index that the filled definition
   does not take. Then the two share no input, and the report is at fault when
   the filling fits it for no input at all.

   With [beside], the program has another hole, whose filling decides the indices
   in the types of these variables. The report excludes a filling only if it does
   so at all values of the indices. Values that contradict [given] exclude nothing,
   since the hole does not run there. But the filling has to fit somewhere that it
   runs. *)
let excluded_by ?(callers = false) ?(beside = []) ?(values = wide_window) ~body r {alternatives; _} (types, annotated) =
  (* A result can show a local function, and then the item's type has its
     parameters too. Only one of the two types counts for a parameter, since each
     has a variable of its own for what the callers choose. *)
  let functions = local_functions body annotated @ [body, List.assoc r.Holes.item types] in
  let rename = List.fold_left (fun sb v -> Defs.VarMap.add v
                                  (Defs.VNam (Defs.var_sort v, "filled " ^ Defs.var_str v)) sb)
      Defs.VarMap.empty (List.concat_map (fun (_, (vs, precondition, ty)) ->
          vs @ Defs.VarSet.elements (Terms.fvs_formula precondition)
          @ Defs.VarSet.elements (Terms.fvs_typ ty)) functions) in
  let taken = List.fold_left (fun taken (definition, (_, _, ty)) ->
      taken @ List.filter (fun (v, _) -> v = None || not (List.mem_assoc v taken))
        (parameter_types definition (Terms.hvsubst_typ rename ty))) [] functions in
  (* Something else than a caller decides a variable that no type quantifies. *)
  let chosen = List.concat_map (fun (_, (vs, _, _)) ->
      List.map (fun v -> Defs.VarMap.find v rename) vs) functions in
  let types, inputs = split_inputs (List.filter (fun v -> List.mem v chosen)
      (Defs.VarSet.elements (Terms.fvs_typs (List.map snd taken)))) in
  let inner = if callers then snd (split_inputs (scope_variables r)) else [] in
  let facts = same_parameters r taken
              @ Terms.hvsubst_formula rename (List.concat_map (fun (_, (_, phi, _)) -> phi) functions)
              @ r.Holes.given in
  let others = snd (split_inputs (scope_variables { r with Holes.bindings =
      List.filter (fun b -> List.mem b.Holes.name beside) r.Holes.bindings })) in
  let fits_under phi = List.exists (fun (more, ty) ->
      let rec some phi = function
        | [] -> not (satisfiable (phi @ r.given)) || fits ~values r ty phi
        | v :: rest -> List.exists (fun value ->
            let phi = equals v value :: phi in
            satisfiable phi && some phi rest) values in
      fits ~values r ty (more @ phi)
      || others <> []
         && some (List.filter (fun atom -> not (List.memq atom r.given)) (more @ phi)) others)
      alternatives in
  let some_input = ref false in
  let deciding facts =
    let decide = List.concat_map (fun (more, ty) ->
        deciding_inputs r ~facts:(more @ facts) ty (inputs @ inner)) alternatives in
    List.filter (fun v -> List.mem v decide) (inputs @ inner) in
  not (List.for_all (fun facts -> at_all_inputs ~facts (deciding facts) (fun phi ->
      not (List.exists (fun (more, _) -> satisfiable (more @ phi)) alternatives)
      || (some_input := true; fits_under phi))) (type_choices r types facts))
  || not !some_input
     && not (List.exists (fun (more, ty) -> fits ~values r ty more) alternatives)
  || others <> []
     && not (List.exists (fun (more, ty) -> fits ~values r ty (more @ facts)) alternatives)
     && List.exists (fun (more, _) -> satisfiable (more @ facts)) alternatives

(* Whether inference refuses the filling [text] where the integer parameters have
   the values that [point] gives with their names. An arm can be unreachable
   there. An expression is filled [in_scope], as {!filled_in_scope} does. *)
let refused_at ?(in_scope = false) ~site source text point =
  let declare = String.concat "" (List.map (fun (name, value) ->
      sp "external let at_%s : Integer (%d) = \"0\"\n" name value) point) in
  let pins = String.concat "" (List.map (fun (name, _) ->
      sp "let _ = Two (%s, at_%s) in " name name) point) in
  (* The definition is the last line, and its first arrow ends the parameters. *)
  let last_line = Option.value ~default:0 (String.rindex_opt source '\n') in
  let body = String.index_from source last_line '>' + 1 in
  let pinned = sp "%s %s%s" (String.sub source 0 body) pins
      (String.sub source body (String.length source - body)) in
  let program = declare
                ^ (if in_scope then filled_in_scope ~site pinned text else filled ~site pinned text) in
  match InvarGenTTest.with_nodeadcode false (fun () -> fst (infer_filled program)) with
  | Mismatch | Out_of_range -> true
  | Accepted | Gave_up -> false

(* Whether inference refuses a constant filling of the type [ty] also where the
   integer parameters have values that the report admits with it. Otherwise only
   the inputs were at fault: no precondition that inference finds leaves some for
   the definition or for one of its arms. The type that the report shows for the
   definition can exclude some inputs whatever the filling is. Three of the
   values are tried, and at each an arm can be unreachable. The definition has no
   written type, because the test restricts its parameters. *)
let refused_at_admitted_inputs ~site ~body source r text ty =
  let precondition = match r.Holes.item_scheme with
    | Some (_, phi, ty) -> same_parameters r (parameter_types body ty) @ phi
    | None -> assert_failure "a report without the type of its definition" in
  let inputs = List.concat_map (fun v ->
      List.filter_map (function
          | {Holes.name; scheme = [], _, (Terms.TCons (CNam "Integer", _) as shown); local = true}
            when Some name = v ->
            let x = Defs.VNam (Defs.Int_sort, "value of " ^ name) in
            Some (name, x, Terms.(Eqty (
                shown, TCons (CNam "Integer", [num (NumDefs.Lin (1, 1, x))]), Defs.dummy_loc)))
          | _ -> None) r.Holes.bindings) (parameters body) in
  let rec points phi = function
    | [] -> if fits r ty phi then [[]] else []
    | (name, x, _) :: rest -> List.concat_map (fun value ->
        let phi = equals x value :: phi in
        if satisfiable phi then List.map (List.cons (name, value)) (points phi rest) else [])
        window in
  let points = points
      (List.map (fun (_, _, is) -> is) inputs @ precondition @ r.Holes.given) inputs in
  let count = List.length points in
  count > 0 && (inputs = [] || List.for_all (fun i -> refused_at ~site source text (List.nth points i))
      (List.sort_uniq compare [0; count / 2; count - 1]))

(* Inference accepts some programs that the checker refutes, and those say
   nothing of a report. It can also give other types when the checker refutes its
   first ones, so [holds] gets the types that the checker accepted. *)
let checked program holds = match infer_types ~check:true program with
  | types -> holds types
  | exception Checker.Rejected _ -> false

(* Whether the report wrongly excludes the filling, with which inference accepts
   the [program] and gives its definitions the [types]. *)
let refutes ?callers ?beside ?values ~body r filling program types =
  let excluded = excluded_by ?callers ?beside ?values ~body r filling in
  excluded types && checked program excluded

type verdict =
  | Agrees
  | Incomplete
  (** Agrees, but the report says that a filling can meet its requirements and
      still make an arm unreachable (#1242). *)
  | Unsettled
  (** Inference accepted no filling, and gave up on every one that the report
      admits. *)
  | Undecided
  (** The first pass found no fault, and the second one reached its time limit
      ({!again_seconds}) without one. *)
  | Refused  (** The hole has no report, and some filling is not accepted. *)
  | Admits of string
  (** Names from {!fillings} or values from {!judge_callers}, separated by spaces. *)
  | Excludes of string
  | Admits_and_excludes of string * string
  | Refuses_needlessly
  | Raised of string
  (** The judge itself stopped at this program, so there is no verdict. *)

let show_verdict = function
  | Agrees -> "Agrees"
  | Incomplete -> "Incomplete"
  | Unsettled -> "Unsettled"
  | Undecided -> "Undecided"
  | Refused -> "Refused"
  | Admits names -> Printf.sprintf "Admits %S" names
  | Excludes names -> Printf.sprintf "Excludes %S" names
  | Admits_and_excludes (admitted, excluded) ->
    Printf.sprintf "Admits_and_excludes (%S, %S)" admitted excluded
  | Refuses_needlessly -> "Refuses_needlessly"
  | Raised msg -> Printf.sprintf "Raised {|%s|}" msg

(** One character for each program a family draws. *)
let mark = function
  | None -> '-'
  (** Inference does not finish the program with its hole, or the family does
      not judge its report. *)
  | Some Agrees -> '='
  | Some Incomplete -> 'i'
  | Some Unsettled -> '?'
  | Some Undecided -> 'u'
  | Some Refused -> 'r'
  | Some (Admits _ | Excludes _ | Admits_and_excludes _ | Refuses_needlessly | Raised _) -> '!'

let is_disagreement verdict = mark (Some verdict) = '!'

(** The names that a verdict joins with spaces. A name such as [(k, k)] has a
    space of its own, inside its parentheses. *)
let split_names names =
  let count c s = List.length (String.split_on_char c s) in
  let rec join = function
    | piece :: next :: rest when count '(' piece > count ')' piece ->
      join ((piece ^ " " ^ next) :: rest)
    | name :: rest -> name :: join rest
    | [] -> [] in
  join (String.split_on_char ' ' names)

(** What a disagreement gets wrong, one item for each filling, so that two
    builds can be compared by item. *)
let wrong_items verdict =
  let items what names = List.map (fun name -> what ^ " " ^ name) (split_names names) in
  match verdict with
  | Agrees | Incomplete | Unsettled | Undecided | Refused -> []
  | Admits names -> items "admits" names
  | Excludes names -> items "excludes" names
  | Admits_and_excludes (admitted, excluded) ->
    items "admits" admitted @ items "excludes" excluded
  | Refuses_needlessly -> ["refuses needlessly"]
  | Raised msg -> ["raised " ^ msg]

let refused_arm =
  "unavailable: a match arm could become unreachable, depending on the hole's value"

let other_result =
  "unavailable: hole requirement depends on a use of a recursive call's result"

let local_result =
  "unavailable: hole requirement depends on an invoked local closure"
let decides_arm =
  "a filling can meet everything listed here and still make a match arm unreachable"

let leaves_out = "the definition can ask more of its inputs than is listed here"

(* Whether the note of the report says that a filling can make an arm
   unreachable. The other note is about the inputs and excuses no filling. *)
let warns_of_dead_code r =
  Option.fold r.Holes.incomplete ~none:false ~some:(fun note -> Aux.contains note decides_arm)

let show_report r =
  String.concat ", " (Holes.goal_str r :: Holes.atoms_str r.Holes.requires
                      @ List.map Holes.implication_str r.Holes.conditional
                      @ Option.to_list r.Holes.incomplete)

(* Whether a filling with these [alternatives] leaves no input for an arm and
   also breaks the conditional requirement that the report has for that arm. *)
let fails_in_dead_arm r alternatives =
  let excludes atoms = List.for_all (fun (facts, ty) ->
      not (satisfiable (Terms.Eqty (Option.get r.Holes.goal, ty, Defs.dummy_loc)
                        :: facts @ atoms @ r.Holes.requires @ r.given))) alternatives in
  List.exists (fun {Holes.premise; conclusion} -> excludes premise && excludes conclusion)
    r.Holes.conditional

(* Whether the refusal of the [program] shows that the report lost a
   requirement. The note {!decides_arm} covers a refusal that only dead code
   explains. Inference finds no numbers for a call in some dead arms
   even where it allows them, so nothing follows if the filling [fails_there]. *)
let blames_report ?on_holes ~fails_there r program =
  not (warns_of_dead_code r)
  || match InvarGenTTest.with_nodeadcode false (fun () ->
      fst (infer_filled ?on_holes program)) with
  | Mismatch -> true
  | Out_of_range -> not fails_there
  | Accepted | Gave_up -> false

(* An arm that says less than its split loses a requirement, although the
   split states it. *)
let check_arms source r =
  (* An arm can state the atoms of a conjunction in another order. *)
  let show_report r =
    let sorted phi = String.concat ", " (List.sort compare (Holes.atoms_str phi)) in
    String.concat "; " (Holes.goal_str r :: sorted r.Holes.requires
      :: List.sort compare (List.map (fun {Holes.premise; conclusion} ->
          sorted premise ^ " ⟹ " ^ sorted conclusion) r.Holes.conditional)
      @ Option.to_list r.Holes.incomplete) in
  let shown = show_report r in
  match r.Holes.split with
  | Some {Holes.arms = [_, Holes.Open one; _, Holes.Open two]; _} ->
    List.iter (fun arm ->
        assert_equal ~msg:("an arm of " ^ source) ~printer:Fun.id shown (show_report arm);
        assert_equal ~msg:("an arm of " ^ source) ~printer:string_of_bool
          r.Holes.any_type arm.Holes.any_type) [one; two]
  | _ -> assert_failure ("not a split with two open arms: " ^ source)

let constructor = function
  | Terms.PCons (Terms.CNam name, _, _), arm -> name, arm
  | _ -> assert_failure "an arm whose pattern is not a constructor's"

(* The refusal of a split says nothing of its arms or its scope, so the report
   has both (#1206). The hole of an arm has the refusal of the split and no
   goal. Returns the open arms. *)
let check_refused_arms ~names source r =
  let arms = match r.Holes.split with
    | Some {Holes.arms; _} -> List.map constructor arms
    | None -> assert_failure ("a refused split without its arms: " ^ source) in
  assert_equal ~msg:("the arms of " ^ source) ~printer:(String.concat ", ")
    names (List.map fst arms);
  assert_bool ("no earlier definition is in scope in " ^ source)
    (List.exists (fun b -> not b.Holes.local) r.Holes.bindings);
  let opened = List.filter_map (function
      | _, Holes.Open arm -> Some arm | _, Holes.Impossible -> None) arms in
  List.iter (fun report ->
      assert_equal ~msg:("an arm of " ^ source) ~printer:Fun.id
        (show_report r) (show_report report);
      assert_bool ("a goal in " ^ source)
        (report.Holes.goal = None && not report.Holes.any_type)) (r :: opened);
  opened

(* An editor applies the replacement of a refused split, which leaves one hole
   for each of its [opened] arms. *)
let check_replacement source r opened =
  let full = prelude ^ source in
  match Holes.split_replacement ~source:full r with
  | None -> assert_failure ("a split without a replacement: " ^ source)
  | Some rep ->
    let applied = InvarGenTTest.apply_replacement ~source:full rep in
    let from = String.length prelude in
    let applied = String.sub applied from (String.length applied - from) in
    let left = ref 0 in
    match infer ~on_holes:(fun rs -> left := !left + List.length rs) applied with
    | () -> assert_equal ~msg:("the holes of " ^ applied) ~printer:string_of_int
              (List.length opened) !left
    | exception exn -> assert_failure (sp "%s\nin %s" (Printexc.to_string exn) applied)

(* The reports on a program's holes, or [None] when inference does not finish
   the program with them. *)
let reports_on source =
  let reports = ref [] in
  match infer ~on_holes:(fun rs -> reports := rs @ !reports) source with
  | exception (Terms.Contradiction _ | Terms.NoAnswer _ | Defs.Attempt_timeout
              | Fun.Finally_raised Defs.Attempt_timeout) -> None
  | exception (Defs.Report_toplevel (msg, _)) when breaks_contract msg <> None -> None
  | () -> Some !reports

(** The report on a program's hole, or [None] when inference does not finish
    the program with its hole. *)
let report_of ?(site = Expression) source =
  let source = open_site site source in
  match reports_on source with
  | None -> None
  | Some reports ->
    (match reports with
     | [r] ->
       (match site, r.Holes.status with
        | Split, Holes.Goal -> check_arms source r
        | Split, Holes.Unavailable _ ->
          check_replacement source r
            (check_refused_arms ~names:["True"; "False"] source r)
        | _ -> ());
       Some r
     | rs -> assert_failure
               (Printf.sprintf "%d reports for %s" (List.length rs) source))

(* The names that a [let rec] around the hole defines. *)
let being_defined source = List.map fst (around_hole (fst (last_definition source)))

(* The programs with a filling that uses a variable in scope, for a hole whose
   report is refused although [0] fits it. Such a report does not show the scope.
   A split beside a [0] in the same place does, even when it is refused (#1206).
   Every local name is a filling here, because only acceptance matters and not
   the type. A function that returns itself has no type whatever the hole must
   be, so the names in {!being_defined} are left out. *)
let scope_probes ~site source =
  match report_of (filled_in_scope source "(let _ = (match True with ?) in 0)") with
  | None | Some {Holes.bindings = []; _} ->
    assert_failure ("a refused hole whose scope is unknown: " ^ source)
  | Some r ->
    let defined = being_defined source in
    let names = List.filter_map (fun {Holes.name; local; _} ->
        if local && not (List.mem name defined) then Some name else None) r.Holes.bindings in
    let expressions = List.map (fun f -> f.text) (scoped_fillings source r) in
    List.map (filled_in_scope ~site source) (List.sort_uniq compare (names @ expressions))

let compare_names r ~accepted ~lost ~excluded =
  let show = String.concat " " in
  match lost, excluded with
  | [], [] ->
    if accepted = [] then Unsettled
    else if r.Holes.incomplete <> None then Incomplete else Agrees
  | _, [] -> Admits (show lost)
  | [], _ -> Excludes (show excluded)
  | _ -> Admits_and_excludes (show lost, show excluded)

(* What each of {!fillings} and {!scoped_fillings} shows of the report [r] when it
   stands at the hole of [source]: its label, whether [r] is to blame if inference
   refuses it, the outcome, and whether [r] wrongly excludes it. *)
let judge_fillings ?callers ?beside ~site source r =
  let body, written = last_definition source in
  let judged = List.map (fun (label, text, ty) ->
      let f = {label; text; alternatives = [[], ty]} in
      f, filled ~site source text, lazy (
          admits ?callers r ty
          && (callers = Some true || admits_at_all_inputs r f
              || not written && refused_at_admitted_inputs ~site ~body source r text ty)))
      fillings
    @ List.map (fun f -> f, filled_in_scope ~site source f.text, lazy (admits_at_all_inputs r f))
      (scoped_fillings source r) in
  List.map (fun (f, program, admitted) ->
      let outcome, types = infer_filled program in
      f.label, lazy (
        Lazy.force admitted
        && blames_report ~fails_there:(fails_in_dead_arm r f.alternatives) r program), outcome,
      outcome = Accepted && refutes ?callers ?beside ~body r f program types) judged

(** The report and the verdict on it, for the fillings of {!fillings} and
    {!scoped_fillings}. The [open_fillings] are further ones that use the
    variables in the scope of the hole. A report of "any type" admits them. A
    refusal is needless only when inference accepts every filling. The report is
    replaced with its [claim], so that a test can judge a wrong one. *)
let judge ?(open_fillings = []) ?callers ?(site = Expression) ?(claim = Fun.id) source =
  let fill source filling = fill ~site source filling in
  match report_of ~site source with
  | None -> None
  | Some r ->
    let r = claim r in
    (* Filling the hole resets the state that prints the report's variables. *)
    let report = show_report r in
    let verdict = match r.Holes.status with
      | Holes.Unavailable _ ->
        if List.for_all (fun filling -> fill source filling = Accepted)
            (List.map (fun (_, filling, _) -> filling) fillings @ open_fillings)
        && List.for_all (fun program -> fst (infer_filled program) = Accepted)
            (scope_probes ~site source)
        then Refuses_needlessly else Refused
      | Holes.Unreached | Holes.Unsolved ->
        assert_failure (Printf.sprintf "%s: %s" source report)
      | Holes.Goal ->
        let results = judge_fillings ?callers ~site source r in
        let names p = List.filter_map (fun ((name, _, _, _) as result) ->
            if p result then Some name else None) results in
        let accepted = names (fun (_, _, o, _) -> o = Accepted) in
        let some_integer = List.exists (fun i -> List.mem i accepted) integers in
        let lost = names (fun (_, blamed, o, _) ->
            (o = Mismatch || o = Out_of_range && some_integer) && Lazy.force blamed)
          @ if not r.Holes.any_type then []
          else List.filter (fun filling ->
              fill source filling = Mismatch
              && blames_report ~fails_there:false r (filled ~site source filling)) open_fillings in
        let excluded = names (fun (_, _, _, excluded) -> excluded) in
        compare_names r ~accepted ~lost ~excluded in
    Some (report, verdict)

(* Whether no program with the filling can refute the report, whatever types
   inference gives it. A report that asks nothing, not even through the types of
   the scope, excludes a filling only when the types that it shows there
   contradict what the filling needs of them. Most fillings are of this kind, and
   inferring them took most of the second pass (#1436). *)
let cannot_refute ~values r {alternatives; _} =
  r.Holes.requires = [] && r.conditional = []
  && (match r.goal with
      | Some (Terms.TVar v) ->
        not (List.mem v (scope_variables r) || Defs.VarSet.mem v (Terms.fvs_formula r.given))
      | _ -> false)
  && List.exists (fun (facts, ty) -> fits ~values r ty facts) alternatives

(** What the second pass finds on a report that {!judge} finds no fault with. *)
type second =
  | No_filling  (** There is no further filling to try. *)
  | Refuting of string list
  (** The labels of the {!further_fillings} that show that the report excludes
      too much. *)
  | Out_of_time of string list
  (** The same for a pass that reached its limit, or that has a filling on which
      inference reached its own. So more fillings can refute the report. *)

let show_second = function
  | No_filling -> "no further filling"
  | Refuting labels -> "refuted by [" ^ String.concat " " labels ^ "]"
  | Out_of_time labels -> "out of time, refuted by [" ^ String.concat " " labels ^ "]"

(* The CPU time that the second pass may take for one program, and for all the
   programs of a family. The second limit leaves the first pass its part of the ten
   minutes that OUnit allows a family. *)
let again_seconds = 60 and again_family_seconds = 360

let seconds_until time = int_of_float (Float.ceil (time -. Sys.time ()))

(* Tries each filling until it is [late]. One that [refutes] could not decide in
   time does not stop the others. *)
let try_fillings ~late refutes fillings =
  let rec go ~undecided found = function
    | [] when undecided || late () -> Out_of_time (List.rev found)
    | [] -> Refuting (List.rev found)
    | _ when late () -> Out_of_time (List.rev found)
    | f :: rest -> match refutes f with
      | true -> go ~undecided (f.label :: found) rest
      | false -> go ~undecided found rest
      | exception exn when is_timeout exn -> go ~undecided:true found rest in
  go ~undecided:false [] fillings

(** The second pass over the report on the hole of [source], for at most [limit]
    seconds. [infer] is that of {!infer_filled}. *)
let judge_again ?(limit = again_seconds) ?infer ?callers ?(claim = Fun.id) source =
  let until = Sys.time () +. float_of_int limit in
  (* Inference has a limit of its own, which stops the clock of one around it. So
     only the judge's own work runs under this one. *)
  let late () = seconds_until until <= 0 in
  let in_time work =
    if late () then raise Defs.Attempt_timeout
    else InvarGenT.with_attempt_timeout (seconds_until until) work in
  let body, _ = last_definition source in
  let refutes_report r f =
    not (in_time (fun () -> cannot_refute ~values:sums_window r f))
    && let program = filled_in_scope source f.text in
       let outcome, types = infer_filled ~raise_timeout:true ?infer program in
       outcome = Accepted
       && let excluded types =
            in_time (fun () -> excluded_by ?callers ~values:sums_window ~body r f types) in
       excluded types && checked program excluded in
  if limit <= 0 then Out_of_time []
  else match Option.map claim (report_of source) with
  | Some ({Holes.status = Holes.Goal; _} as r) ->
    (match in_time (fun () -> further_fillings source r) with
     | [] -> No_filling
     | further -> try_fillings ~late (refutes_report r) further
     | exception exn when is_timeout exn -> Out_of_time [])
  (* {!judge} had a report, so this time inference reached its limit. *)
  | None -> Out_of_time []
  | _ -> assert_failure ("no report to judge again: " ^ source)

(* What an arm gets in place of its hole: the integers, [u : Integer n] and its
   negation. The facts of an arm bound [n], so the last two can suit one arm
   and not the other. Every use below asks for an integer, and the families
   above cover fillings of another type. *)
let arm_fillings {Holes.name; scheme; _} = match name, scheme with
  | "u", ([], _, (Terms.TCons (CNam "Integer", [Terms.Alien (Num_term
      (NumDefs.Lin (1, 1, n)))]) as ty)) ->
    List.filter (fun (name, _, _) -> List.mem name integers) fillings
    @ ["u", "u", ty;
       "-u", "neg u", Terms.(TCons (CNam "Integer", [num (NumDefs.Lin (-1, 1, n))]))]
  | _ -> assert_failure ("not the integer u: " ^ name)

(** Judges a program whose hole is [match s with ?] with [s : Signed n]. It
    fills one arm at a time, leaves a hole in the other, and compares the
    outcome with the filled arm's report.

    The arms share one type, so inference refuses a filling that the other
    arm's requirement excludes. Only when neither report excludes a filling
    does its refusal show a lost requirement. *)
let judge_arms ?callers source =
  let names = ["Natural"; "Negative"] in
  let program ?(other = "?") arm filling =
    let body name = if name = arm then filling else other in
    filled source
      (sp "Natural k -> %s | Negative -> %s" (body "Natural") (body "Negative")) in
  let fill ?other arm filling =
    fst (infer_filled ~on_holes:ignore (program ?other arm filling)) in
  match report_of source with
  | None -> None
  | Some r ->
    let report = show_report r in
    let verdict = match r.Holes.status, r.Holes.split with
      | Holes.Unavailable _, split ->
        let dead = List.filter_map (fun arm -> match constructor arm with
            | name, Holes.Impossible -> Some name
            | _, Holes.Open _ -> None)
            (Option.fold ~none:[] ~some:(fun s -> s.Holes.arms) split) in
        let opened = check_refused_arms ~names source r in
        let accepts arm (_, filling, _) = fill arm filling = Accepted in
        (* Inference can accept a filling in an arm that no value reaches. When
           the other arm must not run, some value reaches this one. *)
        let excluded = List.concat_map (fun arm ->
            List.filter_map (fun (name, filling, _) ->
                if fill ~other:"assert false" arm filling = Accepted
                then Some (sp "%s:%s" arm name) else None) fillings) dead in
        if excluded <> [] then Excludes (String.concat " " excluded)
        else begin
          check_replacement source r opened;
          if List.for_all (fun arm -> List.for_all (accepts arm) fillings) names
          then Refuses_needlessly else Refused
        end
      | Holes.Goal, Some {Holes.arms = [
          Terms.PCons (Terms.CNam "Natural", _, _), Holes.Open natural;
          Terms.PCons (Terms.CNam "Negative", _, _), Holes.Open negative]; _} ->
        (* Filling the hole resets the state that the reports' types need. *)
        let admitted arm =
          (* The arm equates the index of its own variable with that of [u]. *)
          let u = List.find (fun b -> b.Holes.name = "u") arm.Holes.bindings in
          List.map (fun (name, filling, ty) ->
              name, filling, admits ?callers {arm with Holes.bindings = [u]} ty,
              fails_in_dead_arm arm [[], ty])
            (arm_fillings u) in
        let judged = List.combine names [admitted natural; admitted negative] in
        let suits_both name = List.for_all (fun (_, fillings) ->
            List.exists (fun (n, _, admitted, _) -> n = name && admitted) fillings) judged in
        let results = List.concat_map (fun (arm, fillings) ->
            let results = List.map (fun (name, filling, admitted, fails_there) ->
                name, admitted, fill arm filling, lazy (
                  blames_report ~on_holes:ignore ~fails_there r (program arm filling))) fillings in
            let some_integer = List.exists (fun (_, _, o, _) -> o = Accepted) results in
            List.map (fun (name, admitted, o, blamed) ->
                sp "%s:%s" arm name,
                suits_both name && (o = Mismatch || o = Out_of_range && some_integer)
                && Lazy.force blamed,
                not admitted && o = Accepted,
                o = Accepted) results) judged in
        let names p = List.filter_map (fun ((name, _, _, _) as result) ->
            if p result then Some name else None) results in
        compare_names r ~accepted:(names (fun (_, _, _, accepted) -> accepted))
          ~lost:(names (fun (_, lost, _, _) -> lost))
          ~excluded:(names (fun (_, _, excluded, _) -> excluded))
      | _ -> assert_failure (sp "%s: %s" source report) in
    Some (report, verdict)

(** {2 Programs} *)

type gen = {
  int : int -> int;
  numeric_guard : bool;  (** Whether [u] may be compared with a number. *)
}

let pick g choices = List.nth choices (g.int (List.length choices))

(* Each statement ends where the next one starts, so they concatenate. *)
let use g x = match g.int 11 with
  | 0 | 1 -> sp "let _ = positive %s in " x
  | 2 -> sp "let _ = %s + 1 in " x
  | 3 -> sp "assert num %s <= 3; " x
  | 4 -> sp "let _ = Two (%s, 0) in " x
  | 5 -> sp "let (_, _) = %s in " x
  | 6 -> sp "let _ = %s 0 in " x
  | 7 -> sp "let _ = (if %s then 0 else 1) in " x
  | 8 -> sp "let m = function y when %s <= 3 -> True | _ -> False in " x
  | 9 -> sp "let _ = (fun z -> z + 1) %s in " x
  | _ -> sp "let _ = %s in " x

(* [let rec] takes no call on its right, so only a name gets such an alias. *)
let alias g x =
  let is_name = not (String.contains x ' ') in
  match g.int 8 with
  | 0 -> sp "let a = %s in " x, "a"
  | 1 -> sp "let (a, _) = (%s, 0) in " x, "a"
  | 2 -> sp "let a = id %s in " x, "a"
  | 3 when is_name -> sp "let rec a = %s in " x, "a"
  | 3 -> sp "let b = %s in let rec a = b in " x, "a"
  | _ -> "", x

let place g body = match g.int 9 with
  | 0 -> sp "let m = fun y -> (%s0) in " body
  | 1 -> sp "let m = fun y -> (%s0) in let _ = m 0 in " body
  | 2 -> sp "let _ = (match u with True -> (%s0) | False -> 0) in " body
  | 3 when g.numeric_guard ->
    sp "let _ = (match u with y when u <= 10 -> (%s0) | _ -> 0) in " body
  | _ -> body

let uses g x =
  let bind, name = alias g x in
  place g (bind ^ use g name ^ if g.int 4 = 0 then use g name else "")

(* The definition of a function, and a use that passes it the result of the
   recursive function [g], or that relates two such results. About half of the
   functions ignore what they take or give it back (#1099). *)
let passed g =
  let result = pick g ["(g True)"; "(g k)"; "(g (fun z -> z))"] in
  let bind, x = pick g ["", result; "", result; sp "let r = %s in " result, "r"] in
  let name = pick g ["h"; "h"; ""] in
  let called body = if name = "" then "", sp "(%s)" body
    else sp "let rec h = %s in " body, name in
  let helper, callee = called (pick g [
      "fun x -> 0"; "fun _ -> 0"; "fun x -> x"; "fun x -> (x, 0)";
      "fun x -> let m = fun y -> x in 0";
      "fun x -> positive x"; "fun x -> x + 1"; "fun x -> Two (x, 0)";
      "fun x -> let (_, _) = x in 0"; "fun x -> let _ = positive (neg x) in 0"]) in
  let use = pick g [
      sp "let _ = %s %s in " callee x; sp "let _ = %s %s in " callee x;
      sp "let q = %s %s in " callee x;
      sp "let m = fun y -> %s %s in " callee x;
      sp "let _ = %s (fun y -> %s) in " callee x;
      sp "let _ = Two (%s, %s) in " x result;
      sp "let _ = Two (%s, (g 0)) in " x;
      "let m = fun x -> Two (x, g x) in "] in
  helper, bind ^ use

(* A use of the integer [x] beside [y], an integer that the callers choose. *)
let use_beside g x y = pick g [
    sp "assert num %s <= 3; " x; sp "assert num 0 <= %s; " x;
    sp "assert num %s <= %s; " x y; sp "assert num %s <= %s; " y x;
    sp "assert num %s <= 3; " y;
    sp "assert num %s + 1 <= 3; " x; sp "assert num 2 * %s <= 3; " x;
    sp "let _ = Two (%s, %s) in " x y; sp "let _ = Two (%s, 0) in " x;
    sp "let (_, _) = %s in " x; sp "let _ = %s in " x]

let uses_beside g x y =
  String.concat "" (List.init (1 + g.int 3) (fun _ ->
      let use = use_beside g x y in
      match g.int 8 with
      | 0 -> sp "let _ = (match %s with y when %s <= 1 -> (%s0) | _ -> 0) in " y y use
      | 1 -> sp "let m = fun y -> (%s0) in " use
      | _ -> use))

(* Two calls of the function [g]. Most pairs share a result type, so a hole in
   [g] may not have the type of its parameter (#1152). *)
let shared g =
  let call () =
    let result = "g " ^ pick g ["1"; "True"; "u"; "(u, u)"; "(fun z -> z)"] in
    pick g [result; result; sp "g (%s)" result] in
  let one = call () in
  let two = call () in
  pick g [
      sp "Two (%s, %s)" one two; sp "(%s, %s)" one two;
      sp "let _ = Two (%s, %s) in 0" one two;
      sp "(match u with True -> %s | False -> %s)" one two;
      sp "fun x -> Two (g x, %s)" one;
      sp "let h = fun x -> Two (g x, %s) in h True" one;
      sp "let h = fun x -> Two (g x, %s) in (h True, h 1)" one;
      "let h = fun x -> g x in Two (h 1, h True)";
      "let h = fun x -> Two (x, g x) in h 1"]

let maybe_rec g = pick g [""; " rec"]
let hole_result g = pick g [
    "?"; "?"; "?"; "(?, 0)"; "(fun z -> ?)"; "(match u with True -> ? | False -> 0)"]
let callback g = pick g [
    "positive x"; "x + 1"; "x"; "0"; "(x, 0)"; "(if x then 0 else 1)"]

(* A choice in tail position, whose arms can use the integer [x]. *)
let rec choice g depth =
  let arm () =
    if depth > 0 && g.int 4 = 0 then sp "(%s)" (choice g (depth - 1))
    else if g.int 3 = 0 then "0"
    else sp "(%s0)" (pick g [
        "let _ = positive x in "; "let _ = positive x in ";
        "let _ = positive (neg x) in "; "let _ = x + 1 in ";
        "assert num x <= 3; "; "let _ = Two (x, 0) in ";
        "let m = function y when x <= 3 -> True | _ -> False in "]) in
  let scrutinee = pick g ["u"; "v"] in
  let first, second = pick g [
      "True", "False"; "Any k", "None"; "Natural k", "Negative";
      "y when " ^ scrutinee ^ " <= 10", "_"; "y when 0 <= 1", "_";
      "Any k when k <= 3", "_"] in
  let one = arm () in
  sp "match %s with %s -> %s | %s -> %s" scrutinee first one second (arm ())

(* A choice whose result goes on to more code. Its arms use [x], [a] or [b],
   and an arm can be [assert false]. *)
let choice_inside g =
  let x = pick g ["x"; "x"; "x"; "a"; "b"] in
  let bound () = pick g [
      sp "%s <= 0" x; sp "1 <= %s" x; sp "%s <= u" x; sp "u <= %s" x; sp "2 * %s <= 3" x;
      "u <= 10"; sp "%s <= 0 && u <= 3" x; sp "%s <= 3 && %s <= 0" x x] in
  let arm () = pick g [
      sp "positive %s" x; sp "positive (neg %s)" x; sp "below %s 3" x;
      sp "let _ = positive %s in below %s 3" x x; "True"; "True"] in
  let choice = match g.int 4 with
    | 0 -> sp "match u with True -> %s | False -> %s" (arm ()) (arm ())
    | 1 -> sp "match u with y when %s -> %s | _ -> %s" (bound ()) (arm ()) (arm ())
    | _ -> sp "match u with y when %s -> assert false | _ -> %s" (bound ()) (arm ()) in
  let use = pick g [
      sp "let m = (%s) in m" choice; sp "let _ = (%s) in 0" choice;
      sp "Two ((%s), True)" choice; sp "let (m, _) = ((%s), 0) in m" choice;
      sp "let m = (%s) in let _ = positive %s in m" choice x; choice] in
  let pair = pick g ["(x, 1)"; "(x, 1)"; "(1, x)"; "(x, u)"; "(x, fun y -> positive y)"] in
  if x = "x" then use else sp "match %s with (a, b) -> %s" pair use

(* A closure that nothing calls, beside a use of [x]. The report's graph does
   not read the closure's body. The closure can also have a bound on its own
   parameter alone, and share the type of a function that takes [x]. Then it
   can be made outside the hole's scope. *)
let uncalled g =
  let shared = g.int 2 = 0 in
  let v = if shared then "y" else "x" in
  let bound = sp (pick g [format_of_string "%s <= 0"; "3 <= %s"; "%s <= 10"]) v in
  let helper, body, result = pick g [
      "let rec h = fun z -> positive z in ", sp "h %s" v, "True";
      "let rec h = fun z -> assert num z <= 3; 0 in ", sp "h %s" v, "0";
      "", sp "(match y with z when %s -> assert false | _ -> 1)" bound, "1";
      "", sp "(match y with z when %s -> assert false | _ -> 1)" bound, "1";
      "", sp "positive %s" v, "True"; "", "positive y", "True"] in
  let use = pick g [
      "match (x, 1) with (a, b) -> let _ = neg a in b"; "match (x, 1) with (a, b) -> positive a";
      "let b = (match u with True -> positive x | False -> True) in b";
      "let b = (match u with True -> neg x | False -> 0) in b";
      "match u with y when x <= -5 -> assert false | _ -> 1"; "neg x"; "positive x"] in
  let closure = sp "let%s m = fun y -> %s in " (maybe_rec g) body in
  let closure, call =
    if shared then sp "%slet k = fun z -> %s in let _ = Two (m, k) in " closure result,
                   "let _ = k x in "
    else closure, "" in
  if shared && g.int 2 = 0
  then sp "let f = fun u -> %s%s(fun x -> %s%s) ?" helper closure call use
  else sp "let f = fun u -> %s(fun x -> %s%s%s) ?" helper closure call use

(* A function [k] that infers a package, beside a use of [x] in a choice whose
   result goes on to more code. The package can hold [x], and the program can
   open it and use what it finds. *)
let packages g =
  let content () = pick g [
      "x"; "x"; "0"; "neg x"; "(x, 0)"; "x + 1"; "let _ = positive x in x"] in
  let other () = pick g ["x"; "0"; "3"] in
  let define = match g.int 5 with
    | 0 -> sp "efunction True -> %s | False -> %s" (content ()) (other ())
    (* Inference packs the result of the match, or else that of each branch. *)
    | 1 -> sp "efunction y -> (match y with True -> %s | False -> %s)" (content ()) (other ())
    | _ -> sp "efunction y -> %s" (content ()) in
  let ask r = pick g [
      sp "positive %s" r; sp "positive %s" r; sp "positive (neg %s)" r; sp "below %s 3" r;
      sp "let _ = %s + 1 in True" r; sp "let _ = Two (%s, 0) in True" r; "True"; "True"] in
  let opened = pick g [
      ""; ""; sp "let r = k True in let _ = %s in " (ask "r");
      sp "let r = k True in let _ = %s in " (ask "r");
      sp "let m = fun y -> (let r = k True in %s) in " (ask "r")] in
  let choice = match g.int 4 with
    | 0 -> ask "x"
    | 1 -> sp "(match u with y when u <= 3 -> %s | _ -> %s)" (ask "x") (ask "x")
    | _ -> sp "(match u with True -> %s | False -> %s)" (ask "x") (ask "x") in
  let last = pick g [sp "let q = %s in q" choice; sp "let q = %s in q" choice; choice] in
  sp "let k = %s in %s%s" define opened last

(* An inferred package beside an integer [u] that the callers choose. The hole
   is an argument [x], or a value that the package holds. *)
let packages_beside g =
  let inside = g.int 3 = 0 in
  let content () = pick g (
      ["u"; "u + 1"; "3"] @ if inside then ["?"] else ["x"; "x"; "x + 1"; "x + u"; "(x, u)"]) in
  let first = if inside then "?" else content () in
  let content () = if inside then pick g ["u"; "u + 1"; "3"; "0"] else content () in
  let define = match g.int 5 with
    | 0 | 1 -> sp "efunction True -> %s | False -> %s" first (content ())
    (* A function as the only content stops the solver on an assertion. *)
    | 2 | 3 when inside || g.int 2 = 0 ->
      sp "efunction z when %s -> %s | _ -> %s"
        (pick g ["u <= 3"; "0 <= u"; "z <= u"]) first (content ())
    | _ when inside -> sp "efunction True -> %s | False -> %s" (content ()) first
    | _ -> sp "efunction y -> %s" first in
  let ask r =
    let x = if inside then "u" else "x" in
    pick g [
      sp "positive %s" r; sp "below %s 3" r; sp "below %s u" r; sp "below u %s" r;
      sp "below %s %s" x r; sp "below %s %s" r x; sp "let _ = Two (%s, %s) in True" r x;
      sp "let _ = Two (%s, 0) in True" r; sp "let _ = %s + 1 in True" r; "True"] in
  let arg = if String.starts_with ~prefix:"efunction z" define then "u" else "True" in
  let opened = pick g [
      sp "let r = k %s in let _ = %s in " arg (ask "r");
      sp "let r = k %s in let _ = %s in " arg (ask "r");
      sp "let m = fun y -> (let r = k %s in %s) in " arg (ask "r")] in
  let use = if inside then "" else sp "let _ = %s in " (ask "x") in
  let last = pick g ["True"; sp "let q = (match u with y when u <= 3 -> %s | _ -> True) in q"
                       (if inside then "True" else ask "x")] in
  let body = sp "let k = %s in %s%s%s" define opened use last in
  if inside then body else sp "(fun x -> %s) ?" body

(* A package of the result of a match, beside two parameters and an argument [x]
   that the hole gives. When one package around the match fails, inference packs
   the result of each branch, so no branch says anything of another's (#1254). *)
let packed_branches g =
  let before = g.int 3 = 0 in
  let x = if before then "u" else "x" in
  let content () = pick g [
      x; x; "u"; "z"; "0"; x ^ " + 1"; "neg z"; "let _ = positive z in z"] in
  let branches = sp "(match y with True -> %s | False -> %s)" in
  let result = match g.int 5 with
    | 0 -> branches (content ()) (sp "(match u with True -> %s | False -> %s)" (content ()) (content ()))
    | _ -> branches (content ()) (content ()) in
  let ask v = pick g [
      sp "positive %s" v; sp "positive (neg %s)" v; sp "below %s 3" v; "True"] in
  let known = pick g [""; ""; "let _ = Two (x, u) in "; "let _ = Two (x, 0) in ";
                      "let _ = x + 1 in "; "let _ = Two (x, True) in "] in
  let opened = if g.int 4 = 0 then sp "let r = k True in let _ = %s in " (ask "r") else "" in
  let k = sp "let k = efunction y -> %s in " result in
  let uses = sp "let _ = %s in %s" (ask (pick g ["x"; "u"; "z"])) (ask (pick g ["x"; "z"])) in
  if before then sp "%s(fun x -> %s%s%s) ?" k known opened uses
  else sp "(fun x -> %s%s%s%s) ?" known k opened uses

(* The argument [x] goes to functions that return packages, so what follows can
   hold only where the packages have a value (#1318). *)
let package_calls ?(arguments = ["x"; "x"; "x"; "(x + 1)"; "(neg x)"; "u"]) g =
  let call () =
    let argument = pick g arguments in
    match g.int 4 with
    | 0 | 1 -> sp "let a = root %s in let b = a in " argument
    | 2 -> sp "let (a, b) = span %s in " argument
    | _ -> sp "let (a, b) = pk %s in " argument in
  let ask v = pick g [
      sp "Two (%s, 0)" v; sp "Two (%s, 4)" v; sp "Two (%s, u)" v; sp "positive %s" v;
      sp "positive (neg %s)" v; sp "below %s 3" v; sp "below 1 %s" v] in
  let use () = match g.int 4 with
    | 0 -> sp "let _ = (match u with y when u <= 3 -> (let _ = %s in 0) | _ -> 0) in " (ask "x")
    | _ -> sp "let _ = %s in " (ask (pick g ["x"; "x"; "x"; "a"; "b"])) in
  let before = if g.int 3 = 0 then sp "let _ = %s in " (ask "x") else "" in
  let calls = if g.int 4 = 0 then call () ^ call () else call () in
  let body = before ^ calls ^ use () ^ (if g.int 2 = 0 then use () else "") in
  if g.int 5 = 0 then sp "let g = fun _ -> (%s0) in g 0" body else body ^ "0"

(* The same calls, where a package opened around the hole gives [c] and [d]. The
   conditions of the report then depend on values that a filling can use, which no
   family above has (#1363). *)
let package_calls_beneath g =
  let around = pick g ["let c = root u in "; "let c = root u in let d = c + 1 in ";
                       "let (c, d) = span u in "; "let (c, d) = pk u in "] in
  sp "%s(fun x -> %s) ?" around
    (package_calls ~arguments:["c"; "c"; "(c + 1)"; "(neg c)"; "x"; "u"] g)

(* A package whose branches have different types, so that inference packs each
   one. What they share then says more of a parameter than the program does
   (#1318). *)
let packed_apart g =
  let single () = pick g ["x"; "x + 1"; "z"; "0"; "neg z"; "root 3"] in
  let pair () = pick g ["u"; "u"; "pk 0"; "pk z"; "(x, 0)"; "(0, z)"; "(z, x)"] in
  let content = if g.int 2 = 0 then single else pair in
  let last = if g.int 3 = 0 then content () else
      sp "(match v with True -> %s | False -> %s)" (content ()) (content ()) in
  let k = sp "let k = efunction y -> (match y with True -> %s | False -> %s) in " (content ()) last in
  let known = pick g [""; ""; "let (c, d) = u in "; "let _ = z + 1 in "; "let _ = x + 1 in "] in
  let known = if g.int 2 = 0 then known ^ k else k ^ known in
  let use = pick g ["Two (x, 1)"; "Two (x, 1)"; "Two (x, True)"; "positive x"; "below x 3";
                    "Two (x, z)"; "True"] in
  sp "%slet _ = %s in %s" known use (pick g ["True"; "True"; "positive z"])

(* Uses of [x] where a constructor pattern fixes a type, beside one that the
   observation graph does not follow. *)
let refining g x =
  let use () = pick g [
      sp "Two (%s, True)" x; sp "Two (%s, 0)" x; sp "(fun z -> Two (z, True)) %s" x;
      sp "(fun z -> (z, 0)) %s" x; sp "(fun b -> b %s) (fun z -> z)" x] in
  let under = pick g [
      sp "let m = fun s -> (match s with TBool -> (let _ = %s in 0) | TInt -> 0) in " (use ());
      sp "let _ = (match u with TBool -> (let _ = %s in 0) | _ -> 0) in " (use ());
      sp "let rec m = fun s -> (match s with TBool -> (let _ = %s in 0) | TInt -> 0) in let _ = m TInt in "
        (use ())] in
  let beside = pick g [
      ""; sp "let _ = (fun z -> (z, 0)) %s in " x;
      sp "let _ = (match v with True -> (let _ = %s in 0) | False -> 0) in " x] in
  if g.int 2 = 0 then under ^ beside else beside ^ under

(* A match on [s] with a hole in an arm that fixes a type, beside an arm that
   fixes it in another way. The other arm can use [x] too, so it can ask
   something of the hole (#1358). The hole is the whole arm only where [f] is
   [written]. Otherwise inference can finish a program with a split in the hole
   and not the program with [?]. *)
let refining_arms ~written g =
  let use = pick g [
      "?"; "id ?"; "(fun z -> z) ?"; "(fun b -> b ?) (fun z -> z)"; "Two (?, True)";
      "Two (x, ?)"; "Two (?, x)"; "(fun z -> Two (z, x)) ?"; "(fun b -> b ?) (fun z -> Two (z, x))"] in
  let beside = pick g [
      ""; ""; "let _ = Two (x, True) in "; "let _ = Two (x, 0) in "; "let _ = Two (x, v) in ";
      "let _ = (fun z -> Two (z, True)) x in "; "let _ = (match x with True -> 0 | False -> 0) in ";
      "let _ = (match x with TBool -> 0 | _ -> 0) in "; "let _ = positive x in "] ^ "0" in
  let hole = if written && g.int 3 = 0 then "?" else sp "let _ = %s in 0" use in
  let bool, int = if g.int 2 = 0 then hole, beside else beside, hole in
  sp "(match s with TBool -> (%s) | TInt -> (%s))" bool int

(* Two calls of [h], whose hole can have the type of its parameter, and what
   relates their results. The arguments often differ in their index alone
   (#1399). A loop at another index is not here: its report admits the index,
   and a fix must keep the report. *)
let calls_at_indices g =
  let call () = sp "(h %s)" (pick g ["0"; "0"; "1"; "u"; "u"; "(u + 1)"; "v"; "(u, 0)"; "(u, 1)"]) in
  let one = call () in
  let two = call () in
  pick g [
    sp "Two (%s, %s)" one two; sp "Two (%s, %s)" one two;
    sp "let m = fun s -> Two (%s, %s) in 0" one two;
    sp "(%s, %s)" one two;
    sp "(match b with True -> %s | False -> %s)" one two;
    sp "(ematch b with True -> %s | False -> %s)" one two;
    sp "(match s with Zero -> %s | One -> %s)" one two;
    sp "(match s with Zero -> Two (%s, h 0) | One -> Two (%s, h 1))" one two;
    sp "let p = %s in let q = %s in (match s with Zero -> Two (p, q) | One -> Two (p, h 1))" one two;
    sp "let p = %s in (match s with Zero -> Two (p, %s) | One -> Two (p, p))" one two;
    sp "let rec m = fun y -> Two (h y, %s) in 0" one;
    sp "let rec m = fun y -> Two (h y, %s) in m 0" one;
    sp "let rec m = fun y -> h y in Two (m 0, %s)" one]

(* One arm that fixes a type and asks something of the hole, which is in the arm
   or outside the match (#1399). *)
let one_refining_arm g =
  let outside = g.int 2 = 0 in
  let x = if outside then "x" else "?" in
  let asked = pick g [
      sp "Two (%s, v)" x; sp "Two (%s, v)" x; sp "Two (%s, True)" x; sp "Two (%s, 0)" x;
      sp "Two (%s, (v, 0))" x; sp "(fun b -> b %s) (fun z -> Two (z, v))" x; sp "positive %s" x;
      sp "(fun z -> z) %s" x] in
  let arm = sp "TBool -> (let _ = %s in 0)" asked in
  let arms = pick g [
      ""; ""; " | _ -> 0"; " | TInt -> 0";
      if outside then sp " | TInt -> (let _ = %s in 0)" asked else ""] in
  let beside = pick g [""; ""; ""; "let _ = Two (v, True) in "; sp "let _ = Two (%s, v) in "
                         (if outside then "x" else "v")] in
  let body = beside ^ sp (pick g [
      format_of_string "let m = fun s -> (match s with %s) in 0";
      "let m = fun s -> (match s with %s) in 0"; "let rec m = fun s -> (match s with %s) in 0";
      "let m = fun s -> (match s with %s) in m TBool"; "(match u with %s)";
      "(match u with %s)"]) (arm ^ arms) in
  (* An arm that says nothing of types can ask the same. *)
  let body = pick g [
      body; body; body; sp "(match g with Zero -> %s | One -> 0)" body;
      if outside then sp "(match g with Zero -> %s | One -> (let _ = %s in 0))" body asked
      else body] in
  let written = pick g [
      ""; ""; " : ∀a, n. Tag a → a → Gate n → Integer 0";
      " : ∀a, b, n. Tag a → b → Gate n → Integer 0"] in
  gate ^ sp "let f%s = fun u v g -> %s" written (if outside then sp "(fun x -> %s) ?" body else body)

(* What the arms of a match on [w : Tag a] ask of [u], which the callers choose
   (#1436). An arm holds only where [a] is the type that its pattern fixes. A
   package can be opened around the hole's function or beneath it, a guard can
   stand around the match or in an arm, and more code can follow the match. *)
let type_arms g =
  let around, outer = pick g [
      "", []; "", []; "", []; "let c = root u in ", ["c"]; "let (c, _) = pk u in ", ["c"]] in
  let beneath, inner = pick g [
      "", []; "", []; "", []; "let b = root u in ", ["b"]; "let _ = positive x in ", [];
      "let _ = below x 3 in ", []] in
  let ask () =
    let v = pick g (["u"; "u"; "u"] @ outer @ inner) in
    pick g [sp "positive %s" v; sp "positive (neg %s)" v; sp "below %s 3" v; sp "below 2 %s" v] in
  let arm () = match g.int 4 with
    | 0 -> sp "(match u with y when u <= %s -> %s | _ -> True)" (pick g ["1"; "9"]) (ask ())
    | _ -> ask () in
  let one = arm () in
  let other = if g.int 3 = 0 then arm () else "True" in
  let first, second = if g.int 2 = 0 then one, other else other, one in
  let body = sp "(match w with TBool -> %s | TInt -> %s)" first second in
  let body = match g.int 6 with
    | 0 -> sp "(match u with y when u <= 5 -> %s | _ -> True)" body
    | 1 -> sp "let _ = %s in 0" body
    | _ -> body in
  package_functions ^ sp "let f = fun u w -> %s%s" around
    (if beneath = "" && g.int 3 = 0 then sp "let x = ? in %s" body
     else sp "(fun x -> %s%s) ?" beneath body)

(* Uses of [h], the value of a split on [s : Signed n], beside [u : Integer n].
   Some hold only where a guard on [u] or a second match on [s] says so, and
   the facts of an arm can prove, contradict or leave open what they need. *)
let split_uses g =
  let ask () = pick g [
      "positive h"; "positive (neg h)"; "below h 3"; "below h u"; "below u h";
      "below h (neg u)"; "below 1 h"; "assert num h <= 3; True"; "assert num h <= u; True"] in
  let use () = match g.int 5 with
    | 0 -> sp "let _ = %s in " (ask ())
    | 1 -> sp "let _ = (match s with Natural k -> %s | Negative -> True) in " (ask ())
    | 2 -> sp "let _ = (match s with Natural k -> True | Negative -> %s) in " (ask ())
    | _ ->
      let guard = pick g ["0 <= u"; "u <= -1"; "u <= 2"; "-2 <= u"] in
      sp "let m = function y when %s -> %s | _ -> True in " guard (ask ()) in
  let first = use () in
  if g.int 2 = 0 then first ^ use () else first

(* The causes of the known disagreements. *)
let wide_refusal = "#1358: a refusal wider than needed"
let correct = "a correct report, which a fix must keep"
let item_use = "#1100: a use that only the item's constraint shows"
let callers_choose = "#1151: callers that choose an index"
let other_body = "#1151: a bound that the body of another function asserts"
let two_uses = "#1151: two uses of a generalized hole in one bound"
let refined = "#1151: a use under a pattern that fixes a type"
let unread_closure = "#1151: a bound inside a closure that nothing calls"
let reachable = "#1151: an arm that a filling can make unreachable"
let package_beside = "#1210: a package that the definition infers"
let packed_match = "#1254: a match in a package, which inference can also pack branch by branch"
let packed_apart_match = "#1318: a package whose branches have no common type"
let package_choice = "#1210: a package whose other content inference takes for the hole's"
let other_call = "#1267: a recursive call whose result has another index"
let local_call = "#1317: a call of a local function at another type"
let type_arm = "#1384: a requirement beneath a pattern that fixes a type"
let opened_around = "#1384: a value of a package that is opened around the hole"

let through_other = "#1528: a requirement on an input that goes through the value of another hole"

let order = {|order Lo ≤ Hi
datatype Level : order
datacons LLo : Level Lo
datacons LHi : Level Hi
external let flows : ∀o, p[o ≤ p]. Level o → Level p → Bool = "fun _ _ -> true"
external let same_level : ∀o. Level o → Level o → Bool = "fun _ _ -> true"
|}

(* What a recursive call can ask of a function inside its result (#1267). *)
let demands = {|external let same_zero : ((Integer 0 → Integer 0), Bool) → Bool = "fun _ -> true"
external let with_four : ((Integer 0 → Bool), Integer 4) → Bool = "fun _ -> true"
external let from_bool : ((Bool → Integer 4), Bool) → Bool = "fun _ -> true"
external let refined : ((Integer 0 → Tag (Integer 0) → Integer 0), Bool) → Bool = "fun _ -> true"
external let same_tag : ∀a. (a, Tag a) → Bool = "fun _ -> true"
datatype Box : type
datacons Box : ∀a. (a → a) ⟶ Box a
external let zero_box : Box (Integer 0) → Bool = "fun _ -> true"
|}

(* Programs whose hole has no report, each with a filling that inference accepts
   and whose type at the recursive call is another than at the hole. *)
let other_instances = [
  (* Only [g 0] has to be positive, and with [k] in the hole it is 0. *)
  {|let rec g = fun k -> let _ = positive (g 0) in ?|}, "k";
  {|let rec g = fun k -> let rec h = fun x -> positive x in let _ = h (g 0) in ?|}, "k";
  (* The helper passes its argument to another one. *)
  {|let rec g = fun u -> let rec h = fun x -> positive x in let rec k = fun x -> h x in let _ = k (g 0) in ?|},
  "u";
  {|let rec g = fun u -> let _ = u + 1 in let _ = positive (g 0) in ?|}, "u";
  {|let rec g = fun u -> let _ = Two (g True, (1, True)) in ?|}, "(1, u)";
  {|let rec g = fun u -> assert num (g (fun z -> z)) <= 3; ?|}, "(u 2)";
  (* The call can also change the parameter of a function inside the result. *)
  demands ^ {|let rec g = fun u -> let _ = same_zero (g True) in ((fun k -> ?), True)|}, "k";
  demands ^ {|let rec g = fun u -> let _ = same_zero (g True) in ((fun k -> let rec h = fun z -> k in let k = 0 in ?), True)|},
  "(h 0)";
  demands ^ {|let rec g = fun u -> let _ = same_zero (g True) in let rec h = fun k -> ? in (h, True)|},
  "k";
  (* The type [Box a] shows no function. *)
  demands ^ {|let rec g = fun u -> let _ = zero_box (g True) in Box (fun k -> ?)|}, "k";
  demands ^ {|let rec g = fun u -> let _ = zero_box (g True) in let rec h = fun k -> ? in Box h|},
  "k";
  (* The inner call changes the argument, and the outer one needs an integer. *)
  {|let rec f = fun u -> let rec g = fun k -> let a = f True in let _ = a + 1 in ? in g 0|}, "k";
  {|let rec g = fun k -> let rec a = fun x -> g 0 in let _ = a True + 1 in ?|}, "k";
  (* The match makes [k] a Boolean in the arm, but not at the call. *)
  demands ^ {|let rec g = fun u -> let _ = refined (g True) in ((fun k -> fun t -> let _ = same_tag (k, t) in match t with TBool -> ?), True)|},
  "k";
]

(* The same for a call from outside the body of a local function (#1317). *)
let other_local_instances = [
  {|let f = fun u -> let rec g = fun k -> ? in let _ = g 0 + 1 in 0|}, "k";
  (* With [k] in the hole, the second call gives a Boolean. *)
  {|let f = fun u -> let rec g = fun k -> ? in let _ = g 0 + 1 in let _ = g True in 0|}, "k";
  {|let f = fun u -> let rec g = fun k -> ? in (g 0 + 1, g True)|}, "k";
  {|let f = fun u -> let rec g = fun k -> ? in let _ = g u + 1 in let _ = g True in 0|}, "k";
  {|let f = fun u -> let rec g = fun k -> fun j -> ? in let _ = g True 0 + 1 in let _ = g 0 True in 0|},
  "j";
  {|let f = fun u -> let rec g = fun k -> ? in let _ = g (fun z -> z) + 1 in 0|}, "(k 2)";
  {|let f = fun u -> let rec g = fun k -> ? in g 1 + 1|}, "k";
  {|let f = fun u -> let rec g = fun a -> let rec h = fun b -> ? in h in g 1 2 + 1|}, "b";
  {|let f = fun u -> let rec g = fun a -> fun b -> b ? in let _ = g 0 (fun x -> positive x) in 0|}, "a";
  {|let f = fun u -> let rec h = fun z -> ? in let rec a = h in let m = function y when a 0 <= 3 -> True | _ -> False in 0|},
  "z";
  {|let f = fun u -> let rec g = fun z -> ? in let a = function y when g y <= y -> True | _ -> False in 0|},
  "z";
  (* [h 5] does not have to be below 3. *)
  {|let f = fun u -> let rec h = fun k -> (fun x -> let _ = neg x in let m = (match u with True -> 0 | False -> 0) in x) ? in let rec c = fun k -> below (h k) 3 in let _ = h 5 in 0|},
  "k";
  {|let f = fun u -> let rec g = fun k -> let rec h = fun z -> ? in h True in let _ = g 0 + 1 in 0|},
  "k";
  {|let f = fun u -> let rec g = fun k -> ? in let rec h = fun x -> positive x in let m = fun y -> h (g 0) in 0|},
  "k";
  (* The hole can give [b] itself, a value of the type that [b] takes, or what
     [b] passes to its argument. *)
  {|let f = fun u -> let rec g = fun b -> ? in let m = fun y -> (g (fun x -> x + 1)) 0 + 1 in 0|},
  "b";
  "external let any : ∀a. () → a = \"fun () -> assert false\"\n"
  ^ {|let f = fun u -> let rec g = fun b -> let x = any () in let _ = b x in ? in let _ = g (fun y -> y + 1) + 1 in 0|},
  "x";
  {|let f = fun u -> let rec g = fun k -> fun b -> b (fun z -> ?) in let _ = g True (fun h -> h 1 + 1) in 0|},
  "z";
  (* An alias passes on its own argument, or changes it before its own call. *)
  {|let f = fun u -> let rec g = fun k -> ? in let rec a = g in let _ = a 0 + 1 in 0|}, "k";
  {|let f = fun u -> let rec g = fun k -> ? in let a = g in let _ = a 0 + 1 in 0|}, "k";
  {|let f = fun u -> let rec g = fun k -> ? in let rec a = fun x -> g 0 in let _ = a True + 1 in 0|},
  "k";
  {|let f = fun u -> let rec g = fun k -> ? in let rec a = fun x -> g (x, 0) in let _ = a True + 1 in 0|},
  "(match k with (_, y) -> y)";
  demands ^ {|let f = fun u -> let rec g = fun v -> ((fun k -> ?), True) in let m = fun y -> same_zero (g True) in 0|},
  "k";
]

(* Programs that need one type at two chains of calls (#1317). The first filling
   has the goal's type, but it has another type at each chain. The second fits. *)
let shared_types =
  let wrap = "datatype Wrap : type\ndatacons Wrap : ∀a. Two a ⟶ Wrap a\n"
  and same = "external let same : ∀m, n[m = n]. Integer m → Integer n → Bool = \"fun _ _ -> true\"\n" in
  [
    {|let f = fun u -> let rec g = fun k -> Any ? in let m = fun s -> Two (g 0, g 1) in 0|},
    local_result, "k", "0";
    wrap ^ {|let f = fun u -> let rec g = fun k -> Wrap ? in let m = fun s -> Two (g 0, g True) in 0|},
    local_result, "(Two (k, k))", "(Two (0, 0))";
    wrap ^ {|let f = fun u -> let rec g = fun k -> Wrap ? in let m = fun s -> Two (g 0, g 1) in 0|},
    local_result, "(Two (k, k))", "(Two (0, 0))";
    {|let f = fun u -> let rec g = fun k -> Any ? in let m = fun s -> (match s with True -> g 0 | False -> g 1) in 0|},
    local_result, "k", "0";
    (* The calls of [a] and [b] have the same argument. *)
    {|let f = fun u -> let rec g = fun k -> Any ? in let rec a = fun x -> g 0 in let rec b = fun x -> g 1 in let m = fun s -> Two (a 0, b 0) in 0|},
    local_result, "k", "0";
    (* The wrappers pass on different parameters. *)
    {|let f = fun u -> let rec g = fun k -> Any ? in let rec a = fun x y -> g x in let rec b = fun x y -> g y in let m = fun s -> Two (a 0 1, b 0 1) in 0|},
    local_result, "k", "0";
    wrap ^ {|let f = fun u -> let rec g = fun k j -> Wrap ? in let rec a = fun x y -> g x y in let rec b = fun x y -> g y x in let m = fun s -> Two (a 0 True, b 0 True) in 0|},
    local_result, "(Two (k, k))", "(Two (0, 0))";
    (* The chains share the type of an argument. *)
    {|let f = fun u -> let rec g = fun k -> fun s -> let _ = Two (Any ?, s) in 0 in let m = fun s -> let _ = g 0 s in g 1 s in 0|},
    local_result, "k", "0";
    wrap ^ {|let f = fun u -> let rec g = fun k -> fun s -> let _ = Two (Wrap ?, s) in 0 in let m = fun s -> let _ = g 0 s in g True s in 0|},
    local_result, "(Two (k, k))", "(Two (0, 0))";
    (* Two chains go through one call of [a]. *)
    {|let f = fun u -> let rec g = fun k -> Any ? in let rec a = fun x -> (g 0, g 1) in let m = fun s -> (match a 0 with (p, q) -> Two (p, q)) in 0|},
    local_result, "k", "0";
    wrap ^ {|let f = fun u -> let rec g = fun k -> fun s -> let _ = Two (Wrap ?, s) in 0 in let rec a = fun s t -> let _ = g 0 s in g True t in let m = fun s -> a s s in 0|},
    local_result, "(Two (k, k))", "(Two (0, 0))";
    {|let f = fun u -> let rec g = fun k -> fun s -> let _ = Two (Any ?, s) in 0 in let rec a = fun s t -> let _ = g 0 s in g 1 t in let m = fun s -> a s s in 0|},
    local_result, "k", "0";
    (* A bound or an equation relates the two results. *)
    same ^ {|let f = fun u -> let rec g = fun k -> ? + 1 in let m = fun s -> same (g 0) (g 1) in 0|},
    local_result, "k", "0";
    same ^ {|let f = fun u -> let rec g = fun k -> ? + 1 in let m = fun s -> same (g 0 + g 1) 2 in 0|},
    local_result, "k", "0";
    {|let f = fun u -> let rec g = fun k -> ? + 1 in let m = fun s -> below (g 0) (g 1) in 0|},
    local_result, "(neg k)", "0";
    same ^ {|let f = fun u -> let rec g = fun k -> ? + 1 in let m = fun s -> same (g 0) (g 1 + 1) in 0|},
    local_result, "k", "(neg k)";
    {|let rec g = fun k -> let _ = Two (g 0, g 1) in Any ?|}, other_result, "k", "0";
    {|let rec g = fun k -> fun s -> let _ = Two (Any ?, s) in let _ = g 0 s in let _ = g 1 s in 0|},
    other_result, "k", "0";
    wrap ^ {|let rec g = fun k -> let _ = Two (g 0, g True) in Wrap ?|},
    other_result, "(Two (k, k))", "(Two (0, 0))";
  ]

(* The two chains pass the same argument to [g], so [k] fits. The rule compares
   the chains and not their arguments, so it withholds these right reports. *)
let withheld_right = [
  {|let f = fun u -> let rec g = fun k -> Any ? in let rec a = g in let m = fun s -> Two (a 0, g 0) in 0|};
  {|let f = fun u -> let rec g = fun k -> Any ? in let rec a = fun x -> g x in let rec b = fun x -> g x in let m = fun s -> Two (a 0, b 0) in 0|};
  {|let f = fun u -> let rec g = fun k -> Any ? in let rec loop = fun x -> match u with True -> loop x | False -> g x in 0|};
]

type family = {
  name : string;
  numeric_guard : bool;
  open_fillings : string list;  (** See {!judge}. *)
  callers : bool;  (** See {!admits}. *)
  generate : gen -> string;
  marks : string;  (** The {!mark} of each program in the fixed run. *)
  known : (string * (string * verdict) list) list;
  (** The fixed run's disagreements, by cause. *)
}

let families = [
  { name = "a bound hole"; numeric_guard = true; open_fillings = []; callers = false;
    generate = (fun g ->
      sp "let f = fun u -> let%s h = ? in %s0" (maybe_rec g) (uses g "h"));
    marks = "r=iri=r-=rr==-====-=-=i==r====";
    known = [] };
  { name = "a local function's result"; numeric_guard = true; open_fillings = []; callers = false;
    generate = (fun g ->
      sp "let f = fun u -> let%s g = fun k -> %s in %s0"
        (maybe_rec g) (hole_result g) (uses g "(g True)"));
    marks = "----====i=---==-=i====-=-=====";
    known = [] };
  { name = "a local recursive call"; numeric_guard = true; open_fillings = []; callers = false;
    generate = (fun g ->
      sp "let f = fun u -> let rec g = fun k -> %s%s in %s"
        (uses g "(g True)") (hole_result g)
        (pick g ["g True"; "g"; "let _ = g True in 0"]));
    marks = "==r---ri=-=r==-irrr-==-=r-=r=-";
    known = [] };
  { name = "a recursive result passed on"; numeric_guard = false;
    open_fillings = ["(k, k)"]; callers = false;
    generate = (fun g ->
      let helper, use = passed g in
      sp "let f = fun u -> %slet rec g = fun k -> %s%s in %s"
        helper use (hole_result g) (pick g ["g True"; "g"; "let _ = g True in 0"]));
    marks = "=--=r==r==rrrr=======r=rrrr-=r";
    known = [] };
  { name = "calls that share a result"; numeric_guard = false; callers = false;
    open_fillings = ["(k, k)"; "(u, k)"];
    generate = (fun g ->
      let maybe_rec = maybe_rec g in
      let result = pick g [
          "(fun _ -> ?)"; "(fun _ -> ?)"; "(fun _ -> (?, 0))";
          "(match u with True -> ? | False -> g True)"] in
      sp "let f = fun u -> let%s g = fun k -> %s in %s"
        (if String.ends_with ~suffix:"g True)" result then " rec" else maybe_rec)
        result (shared g));
    marks = "r=---=r=-=--=-=-=-=-rrr-r--r-=";
    known = [] };
  { name = "a toplevel recursive call"; numeric_guard = false; open_fillings = []; callers = false;
    generate = (fun g ->
      sp "let rec g = fun u -> %s%s" (uses g "(g True)") (hole_result g));
    marks = "-=-=-=======-====r=----===-==i";
    known = [] };
  { name = "a toplevel recursive call with another argument"; numeric_guard = false;
    open_fillings = []; callers = false;
    generate = (fun g ->
      let parameters, call = pick g [
          "u", "(g 0)"; "u", "(g 0)"; "u", "(g u)"; "u", "(g (u, 0))"; "u", "(g (fun z -> z))";
          "v u", "(g True u)"; "v u", "(g True u)"; "v u", "(g 0 u)"; "v u", "(g u v)";
          "v u", "(g True (u + 1))"] in
      let known = pick g [""; ""; "let _ = u + 1 in "; "let _ = positive u in "] in
      let result = pick g ["?"; "?"; "?"; "(?, 0)"; "(fun z -> ?)"] in
      sp "let rec g = fun %s -> %s%s%s" parameters known (uses g call) result);
    marks = "-r=---==-==----r---=---rrrr-rr";
    known = [] };
  { name = "a function inside a recursive result"; numeric_guard = false;
    open_fillings = []; callers = false;
    generate = (fun g ->
      let known, arguments = pick g [
          "", ["0"; "0"; "True"; "u"; "(fun z -> z)"]; "", ["0"; "0"; "True"; "u"; "(fun z -> z)"];
          "let _ = k + 1 in ", ["0"; "4"]; "let _ = positive k in ", ["0"; "4"]] in
      let body = known ^ "?" in
      let result = pick g [
          sp "((fun k -> %s), True)" body; sp "((fun k -> %s), True)" body;
          sp "let rec h = fun k -> %s in (h, True)" body] in
      let value = sp "(m %s)" (pick g arguments) in
      let use = pick g [
          sp "let _ = positive %s in " value; sp "let _ = %s + 1 in " value;
          sp "assert num %s <= 3; " value; sp "let _ = Two (%s, 0) in " value;
          sp "let _ = Two (%s, True) in " value; sp "let _ = %s in " value] in
      sp "let rec g = fun u -> let (m, _) = %s in %s%s"
        (pick g ["g True"; "g True"; "g u"; "g 0"]) use result);
    marks = "===r==r=rrrr=rr=rrrr=r==rrr==r";
    known = [] };
  { name = "a local function called with another argument"; numeric_guard = false;
    open_fillings = []; callers = false;
    generate = (fun g ->
      let result = pick g [
          "?"; "?"; "?"; "? + 1"; "let j = k in ?"; "(match u with True -> ? | False -> 0)"] in
      let argument = pick g ["0"; "0"; "u"; "True"; "True"; "(u, 0)"; "(fun z -> z)"] in
      let alias, call = pick g [
          "", "g"; "", "g"; "", "g"; "let rec a = g in ", "a"; "let a = g in ", "a";
          "let rec a = fun x -> g 0 in ", "a"; "let rec a = fun x -> g (x, 0) in ", "a"] in
      let use = sp (pick g [
          format_of_string "let _ = %s + 1 in "; "let _ = %s + 1 in ";
          "let _ = (fun z -> z + 1) %s in "; "let a = id %s in let _ = a + 1 in ";
          "let rec h = fun x -> positive x in let m = fun y -> h %s in ";
          "let m = fun y -> %s + 1 in "; "let _ = %s in "]) (sp "(%s %s)" call argument) in
      let other = pick g [""; ""; "let _ = g True in "; "let _ = g 0 in "] in
      sp "let f = fun u -> let rec g = fun k -> %s in %s%s%s0" result alias use other);
    marks = "rr==r=r===r=========rrr==rr==r";
    known = [] };
  { name = "a callback's argument"; numeric_guard = true; open_fillings = []; callers = false;
    generate = (fun g ->
      sp "let f = fun u -> let%s h = ? in let%s g = fun b -> %s in let _ = g (fun x -> %s) in 0"
        (maybe_rec g) (maybe_rec g)
        (pick g ["b h"; "b h"; "b (id h)"; "(let _ = b h in 0)"; "(b h, 0)"])
        (callback g));
    marks = "=========-===--r============-=";
    known = [] };
  { name = "an argument"; numeric_guard = true; open_fillings = []; callers = false;
    generate = (fun g ->
      sp "let f = fun u -> (fun x -> %s0) ?" (uses g "x"));
    marks = "=-=====i-====-=-=-==r=========";
    known = [] };
  { name = "a choice's arms"; numeric_guard = true; open_fillings = []; callers = false;
    generate = (fun g -> sp "let f = fun u v -> (fun x -> %s) ?" (choice g 1));
    marks = "==-===r-====i====r=i=i========";
    known = [] };
  { name = "a choice before more code"; numeric_guard = true; open_fillings = []; callers = false;
    generate = (fun g -> sp "let f = fun u -> (fun x -> %s) ?" (choice_inside g));
    marks = "==r-i====r--=-==ii===rii=r=i==";
    known = [] };
  { name = "a closure that nothing calls"; numeric_guard = true; open_fillings = []; callers = false;
    generate = uncalled;
    marks = "==============================";
    known = [] };
  { name = "an inferred package"; numeric_guard = true; open_fillings = []; callers = false;
    generate = (fun g -> sp "let f = fun u -> (fun x -> %s) ?" (packages g));
    marks = "----=r-=-rr-r===r--=r-=r=r===-";
    known = [] };
  { name = "a package and an input"; numeric_guard = true; open_fillings = []; callers = true;
    generate = (fun g ->
      let facts = pick g [""; ""; "[0 ≤ n]"; "[n ≤ 3]"] in
      sp "let f : ∀n%s. Integer n → Bool = fun u -> %s" facts (packages_beside g));
    marks = "=rr---r--r-r-=-=---=r--r-!-=--";
    known = [
      wide_refusal, [
        {|let f : ∀n[0 ≤ n]. Integer n → Bool = fun u -> let k = efunction z when z <= u -> ? | _ -> 3 in let m = fun y -> (let r = k u in let _ = r + 1 in True) in True|},
        Refuses_needlessly;
      ];
    ] };
  { name = "a match in a package"; numeric_guard = true; open_fillings = []; callers = false;
    generate = (fun g ->
      let written = pick g [""; ""; " : ∀n, k. Integer n → Integer k → Bool";
                            " : ∀a, b. a → b → Bool"] in
      sp "let f%s = fun u z -> %s" written (packed_branches g));
    marks = "-r--r---=r=-=--=-=--=-=--r-=r!";
    known = [
      packed_match, [
        (* Any type fits the hole, but the branches make [z] 0. *)
        {|let f = fun u z -> let k = efunction y -> (match y with True -> neg z | False -> z) in (fun x -> let _ = positive z in below z 3) ?|},
        Refuses_needlessly;
      ];
    ] };
  { name = "an argument of a package's function"; numeric_guard = true; open_fillings = [];
    callers = false;
    generate = (fun g ->
      package_functions ^ sp "let f = fun u -> (fun x -> %s) ?" (package_calls g));
    marks = "=rrr-rr---=r=rr-===--rr-rrr-r=";
    known = [] };
  { name = "a package of a parameter"; numeric_guard = true; open_fillings = []; callers = false;
    generate = (fun g ->
      package_functions ^ sp "let f = fun u v z -> (fun x -> %s) ?" (packed_apart g));
    marks = "===rrr=r=-!r==-==r==r=r=r!r=r=";
    known = [
      (* Every filling of the judge fits the hole, but the package decides the
         type of [x] or [u]. *)
      packed_apart_match, List.map (fun source -> package_functions ^ source, Refuses_needlessly) [
        {|let f = fun u v z -> (fun x -> let _ = z + 1 in let k = efunction y -> (match y with True -> pk 0 | False -> (z, x)) in let _ = True in positive z) ?|};
        {|let f = fun u v z -> (fun x -> let _ = z + 1 in let k = efunction y -> (match y with True -> u | False -> (match v with True -> (x, 0) | False -> pk z)) in let _ = True in positive z) ?|};
      ];
    ] };
  { name = "a type-refining pattern"; numeric_guard = false; open_fillings = []; callers = false;
    generate = (fun g -> match g.int 4 with
      | 0 -> sp "let f = fun u v -> let h = ? in %s0" (refining g "h")
      | 1 -> sp "let f = fun u v -> let rec h = ? in %s0" (refining g "h")
      | 2 -> sp "let f = fun u v -> (fun x -> %s0) ?" (refining g "x")
      | _ -> sp "let f = fun u v -> let rec g = fun k -> ? in %s0" (refining g "(g 0)"));
    marks = "rrr=r==rrrrrrrrrrrrrrrr=r=====";
    known = [] };
  { name = "a hole in a type-refining arm"; numeric_guard = false; open_fillings = [];
    callers = false;
    generate = (fun g ->
      let shape = g.int 4 in
      let arms = refining_arms ~written:(shape = 3) g in
      let beneath = pick g [
          format_of_string "let m = fun s -> %s in 0"; "let rec m = fun s -> %s in m TInt";
          "let rec m = fun s -> %s in m TBool"; "(fun s -> %s) u"] in
      match shape with
      | 0 -> sp "let f = fun u v x -> %s" (sp beneath arms)
      | 1 -> sp "let f = fun u v -> let rec h = fun x -> %s in 0" (sp beneath arms)
      | 2 -> sp "let f = fun u v -> (fun x -> %s) v" (sp beneath arms)
      | _ -> sp "let f : ∀a, b. a → Tag a → b → Integer 0 = fun v s x -> %s" arms);
    marks = "r=r-==-=r=====rrr-rr==rrrrrr==";
    known = [] };
  { name = "calls at two indices"; numeric_guard = false; open_fillings = []; callers = false;
    generate = (fun g ->
      let result = pick g [
          "?"; "?"; "?"; "(?, 0)"; "(let _ = k in ?)";
          "(match b with True -> ? | False -> h k)"] in
      let uses = calls_at_indices g in
      gate ^ if g.int 3 = 0
      then sp "let f : ∀n, m. Integer n → Integer m → Bool → Gate n → Bool = fun u v b s -> let rec h = fun k -> %s in let _ = %s in True"
          result uses
      else sp "let f = fun u v b s -> let rec h = fun k -> %s in %s" result uses);
    marks = "===r==rr==r========r!=====rr==";
    known = [
      "with [u : Integer n] and [s : Gate n] written, inference accepts [k]", [
        {|datatype Gate : int
datacons Zero : Gate 0
datacons One : Gate 1
let f = fun u v b s -> let rec h = fun k -> (match b with True -> ? | False -> h k) in let p = (h u) in let q = (h 0) in (match s with Zero -> Two (p, q) | One -> Two (p, h 1))|},
        Admits "k";
      ];
    ] };
  { name = "one type-refining arm"; numeric_guard = false; open_fillings = []; callers = false;
    generate = one_refining_arm;
    marks = "r-=-=r==-==-=-ri?==r==r-=r=r=-";
    known = [] };
  { name = "a signature"; numeric_guard = true; open_fillings = []; callers = true;
    generate = (fun g ->
      let facts = pick g [""; ""; "[0 ≤ n]"; "[n ≤ 3]"] in
      let rec_ = maybe_rec g in
      sp "let f : ∀n%s. Integer n → Bool = fun u -> let%s h = ? in %sTrue"
        facts rec_ (uses_beside g "h" "u"));
    marks = "====r-=-====-===-r-=r--==--=?=";
    known = [] };
  { name = "an input beside the hole"; numeric_guard = true; open_fillings = []; callers = false;
    generate = (fun g ->
      let use () = match g.int 3 with
        | 0 -> uses_beside g "x" "u"
        | 1 ->
          let guard = pick g ["x <= u"; "u <= x"; "u <= -1"; "0 <= u"; "x <= 1"] in
          sp "let m = function y when %s -> %s | _ -> True in " guard
            (pick g ["below x u"; "below u x"; "below x 3"; "positive x"; "positive (neg x)"])
        | _ -> sp "let _ = (match u with y when %s -> assert false | _ -> 0) in "
                 (pick g ["x <= u"; "u <= x"; "x <= 0"; "u <= 0"]) in
      let first = use () in
      let second = use () in
      sp "let f = fun u -> (fun x -> %s%sTrue) ?" first second);
    marks = "=--=rri=--=i-==r-=ii=--==-=r-r";
    known = [] };
  { name = "a local signature"; numeric_guard = true; open_fillings = []; callers = true;
    generate = (fun g ->
      let before, inside = pick g ["", "let h = ? in "; "", "let rec h = ? in ";
                                   "let h = ? in ", ""; "let rec h = ? in ", ""] in
      sp "let f = fun w -> %slet rec m : ∀n. Integer n → Bool = fun u -> %s%sTrue in True"
        before inside (uses_beside g "h" "u"));
    marks = "--==r-=-r=--r--r-=?rr=-===-r--";
    known = [] };
  { name = "a constructor pattern"; numeric_guard = true; open_fillings = []; callers = true;
    generate = (fun g ->
      let before, inside = pick g ["", "let h = ? in "; "", "let rec h = ? in ";
                                   "let h = ? in ", ""; "let rec h = ? in ", ""] in
      sp "let f = fun b -> %smatch b with Packed u -> %s%sTrue"
        before inside (uses_beside g "h" "u"));
    marks = "-=rr=-===-=-r=--r=rrr=--=r?=r-";
    known = [] };
  { name = "a let beside a package"; numeric_guard = true; open_fillings = []; callers = false;
    generate = (fun g ->
      let maybe_rec = maybe_rec g in
      let first = if g.int 2 = 0 then uses g "h" else uses_beside g "h" "u" in
      let second = if g.int 2 = 0 then "" else
          let guard = pick g ["h <= u"; "u <= h"; "u <= -1"; "0 <= u"; "h <= 1"] in
          sp "let m = function y when %s -> %s | _ -> %s in " guard
            (pick g ["below h u"; "below u h"; "below h 3"; "positive h"; "positive (neg h)"])
            (pick g ["True"; "True"; "below h 3"; "positive h"]) in
      package ^ sp "let f = fun u -> let%s h = ? in %s%sTrue" maybe_rec first second);
    marks = "-=i=r==i-=ir==i-===r=r-===r=i-";
    known = [] };
  { name = "a multiple"; numeric_guard = true; open_fillings = []; callers = false;
    generate = (fun g ->
      let rec_ = maybe_rec g in
      let factor = pick g ["2"; "3"; "-2"; "0"; "1"] in
      let use = pick g [
          sp "assert num %s * h <= 3; " factor; sp "assert num 0 <= %s * h; " factor;
          sp "assert num %s * h + 1 <= 3; " factor; sp "let _ = Two (%s * h, 0) in " factor;
          sp "let _ = Two (%s * h, 8) in " factor;
          sp "let _ = positive (%s * h) in " factor;
          sp "assert num h + %s * h <= 3; " factor] in
      place g (sp "let%s h = ? in " rec_ ^ use) |> sp "let f = fun u -> %s0");
    marks = "==============================";
    known = [] };
  { name = "a hole under a constructor"; numeric_guard = true; open_fillings = []; callers = false;
    generate = (fun g ->
      let use () = pick g [
          "let _ = Two (h, Cell 0) in "; "let _ = Two (h, Cell four) in "; "let _ = h in ";
          "let _ = positive (content h) in "; "assert num (content h) <= 3; ";
          "let _ = (match h with Cell x -> assert num x <= 3; 0) in ";
          "let _ = content h + 1 in "] in
      let rec_ = maybe_rec g in
      let bind = pick g ["Cell ?"; "Cell ?"; "Cell ?"; "Cell (? + 1)"; "(Cell ?, 0)"] in
      let bind = if bind = "(Cell ?, 0)" then sp "let (h, _) = %s in " bind
        else sp "let%s h = %s in " rec_ bind in
      let first = use () in
      sp "let f = fun u -> %s%s%s0" bind first (if g.int 3 = 0 then use () else ""));
    marks = "r-==r=====r-==========r=-==r=r";
    known = [] };
  { name = "a local helper"; numeric_guard = false; open_fillings = []; callers = false;
    generate = (fun g ->
      let body = pick g [
          "positive x"; "x + 1"; "0"; "x"; "let _ = positive x in x"; "assert num x <= 3; 0";
          "(match u with True -> positive x | False -> True)"; "fun y -> below x y"] in
      let helper = sp "let rec h = fun x -> %s in " body in
      let call x = pick g [
          sp "let _ = h %s in " x; sp "let _ = h %s in " x; sp "let m = fun y -> h %s in " x;
          sp "let _ = h (id %s) in " x; "let _ = h 0 in "] in
      match g.int 4 with
      | 0 -> sp "let f = fun u -> %slet p = ? in %s0" helper (call "p")
      | 1 -> sp "let f = fun u -> %slet rec p = ? in %s0" helper (call "p")
      | 2 -> sp "let rec g = fun u -> %s%s?" helper (call "(g True)")
      | _ -> sp "let f = fun u -> %slet rec g = fun k -> ? in %s0" helper (call "(g 0)"));
    marks = "=r========r===rr====r===rr=r=r";
    known = [] };
]

(* Judging one of these programs can take over half a minute: inference tries
   thousands of answers before it refuses a filling (#1363). So {!programs} draws
   half as many of them, and {!sweeps} gives them no second pass, which would take
   longer than the ten minutes that OUnit allows a family. *)
let costly_families = [
  { name = "an argument beneath an opened package"; numeric_guard = true; open_fillings = [];
    callers = true;
    generate = (fun g ->
      package_functions ^ sp "let f = fun u -> %s" (package_calls_beneath g));
    marks = "==--=r--==r=---";
    known = [] };
]

(* The report has to say what these programs ask of [u], so {!judge_callers}
   judges them. *)
let caller_families = [
  { name = "a requirement beneath a pattern that fixes a type"; numeric_guard = true;
    open_fillings = []; callers = false; generate = type_arms;
    marks = "=====-===r=!==!==r===!=!r!=!!r";
    known = [
      type_arm, List.map (fun source -> package_functions ^ source, Refuses_needlessly) [
        {|let f = fun u w -> (fun x -> let b = root u in (match w with TBool -> below b 3 | TInt -> (match u with y when u <= 9 -> below u 3 | _ -> True))) ?|};
        {|let f = fun u w -> let c = root u in (fun x -> let b = root u in (match w with TBool -> True | TInt -> positive (neg c))) ?|};
        {|let f = fun u w -> let c = root u in let x = ? in let _ = (match w with TBool -> below u 3 | TInt -> True) in 0|};
        {|let f = fun u w -> let c = root u in let x = ? in (match w with TBool -> (match u with y when u <= 9 -> positive c | _ -> True) | TInt -> below u 3)|};
        {|let f = fun u w -> let c = root u in (fun x -> let b = root u in (match w with TBool -> True | TInt -> positive (neg u))) ?|};
        {|let f = fun u w -> let (c, _) = pk u in (fun x -> let b = root u in (match w with TBool -> (match u with y when u <= 1 -> positive (neg u) | _ -> True) | TInt -> below b 3)) ?|};
        {|let f = fun u w -> let (c, _) = pk u in (fun x -> let b = root u in let _ = (match w with TBool -> True | TInt -> below 2 u) in 0) ?|};
      ];
    ] };
]

(* Programs of these families get a second hole. They are named, so that a new
   family leaves the programs alone. *)
let sources_beside = [
  "a bound hole"; "a local function's result"; "a toplevel recursive call"; "an argument";
  "a choice's arms"; "a choice before more code"; "an argument of a package's function";
  "a type-refining pattern"; "a signature"; "an input beside the hole"; "a constructor pattern";
  "a let beside a package"; "a local helper"; "a hole under a constructor"]

let replace_span source (from, upto) text =
  String.sub source 0 from ^ text ^ String.sub source upto (String.length source - upto)

(* Where an expression starts in the last definition of [source]. *)
let starts source =
  let last_line = String.rindex source '\n' + 1 in
  List.filter_map (fun i ->
      if i > last_line && List.exists (fun before ->
          let n = String.length before in String.sub source (i - n) n = before) ["-> "; " in "]
      then Some (i, i) else None) (List.init (String.length source) Fun.id)

(* The parts of the last definition that [select] gives for its expressions and
   that do not have its hole. *)
let parts select source =
  let found = ref [] in
  let rec visit e =
    found := List.filter (fun e -> Terms.expr_holes e = []) (select e) @ !found;
    ignore (Terms.map_subexprs (fun e -> visit e; e) e) in
  visit (fst (last_definition source));
  List.map (fun e ->
      let loc = Terms.expr_loc e and before = String.length prelude in
      loc.Defs.beg_pos.pos_cnum - before, loc.Defs.end_pos.pos_cnum - before) !found

(* A program of two holes: one of the [places] of a program of one hole gets the
   code of [second], which has the new hole. Either hole can be the one whose
   report is judged. *)
let rec beside_another places second g =
  let name = pick g sources_beside in
  let family = List.find (fun (f : family) -> f.name = name) families in
  let source = family.generate { g with numeric_guard = family.numeric_guard } in
  let after prefix = String.sub source (String.length prefix)
      (String.length source - String.length prefix) in
  let source = package_functions ^
    (if String.starts_with ~prefix:package_functions source then after package_functions
     else if String.starts_with ~prefix:package source then after package else source) in
  match places source with
  | [] -> beside_another places second g
  | places ->
    let place = pick g places in
    let mark text = replace_hole text (other_mark ^ "?") in
    let second = second g in
    if g.int 2 = 0 then replace_span source place (mark second)
    else String.concat second
        (String.split_on_char '\001' (mark (replace_span source place "\001")))

let beside_families = List.map (fun (name, marks, places, second) ->
    { name; numeric_guard = true; open_fillings = []; callers = false;
      generate = beside_another places second; marks; known = [] }) [
    "a let", "=--r--=r=-", starts, (fun _ -> "let other = ? in ");
    (* Most reports that lost the type of their goal in #1504 are of this kind. *)
    "a let after that of the hole", "ii==---r=-",
    (fun source -> List.filter (fun (i, _) ->
         String.ends_with ~suffix:"= ? in " (String.sub source 0 i)) (starts source)),
    (fun _ -> "let other = ? in ");
    "a recursive let", "-=-i===r--", starts, (fun _ -> "let rec other = ? in ");
    "a let that is used", "ir-rr-rr-i", starts, (fun g -> "let other = ? in " ^ pick g [
        "let _ = positive other in "; "let _ = Two (other, 0) in "; "let _ = Two (other, 4) in "]);
    "a function's result", "====r=====", starts,
    (fun _ -> "let giver = fun _ -> ? in let other = giver 0 in ");
    "a component", "=r===-===?", starts, (fun g -> pick g [
        "let _ = (?, 0) in "; "let (other, _) = (?, 0) in let again = other in "]);
    "in place of a right side", "=-r=r==-=i",
    parts (function Terms.(Letin (_, _, e, _, _) | Letrec (_, _, _, e, _, _)) -> [e] | _ -> []),
    (fun _ -> "?");
    "in place of an argument", "=r==-?r===",
    parts (function Terms.App (_, e, _) -> [e] | Terms.Cons (_, es, _) -> es | _ -> []),
    (* The parser takes the hole of [if ?] for a guard. *)
    (fun _ -> "(?)");
  ]

(* The hole of each program is a split on [s : Signed n]. The function has a
   written signature. Without one, inference can accept a filling by refusing
   the callers that reach its arm, and the arm's report describes those. *)
let arm_families = [
  { name = "arms with facts"; numeric_guard = true; open_fillings = []; callers = true;
    generate = (fun g ->
      let facts = pick g [""; ""; "[n ≤ 3]"; "[-3 ≤ n]"] in
      let body = pick g [
          format_of_string "let h = (match s with ?) in %sTrue";
          "(fun h -> %sTrue) (match s with ?)"; "(fun h -> %sTrue) (match s with ?)"] in
      sp "let f : ∀n%s. Signed n → Integer n → Bool = fun s u -> %s"
        facts (sp body (split_uses g)));
    marks = "====???=r?======?-r?-==-==?===";
    known = [] };
]

(* Nothing is written here, so inference finds the index of [s] or a
   precondition on it, and a filling can make it find another. Only refused
   splits are judged. *)
let refused_families = [
  { name = "arms of an index that inference finds"; numeric_guard = true;
    open_fillings = []; callers = false;
    generate = (fun g ->
      let scrutinee = pick g ["signed u"; "signed u"; "signed u"; "signed (neg u)"; "signed zero"] in
      let dead () =
        let bound = sp (pick g [format_of_string "h <= %s"; "%s <= h"])
            (pick g ["u"; "u"; "u"; "0"]) in
        sp "let m = (match u with y when %s -> assert false | _ -> %s) in " bound
          (pick g ["True"; "let _ = positive h in below h 3"; "let _ = below h 3 in below u h"]) in
      let uses = pick g ["", ""; "", ""; split_uses g, ""; "", split_uses g]
                 |> fun (before, after) -> before ^ dead () ^ after in
      let body = pick g [
          format_of_string "let h = (match s with ?) in %sTrue";
          "(fun h -> %sTrue) (match s with ?)"] in
      sp "let f = fun u -> let s = %s in %s" scrutinee (sp body uses));
    marks = "-r--r---rrrrr-------r-rr--r-r-";
    known = [] };
]

(* At [-1] some [v] meets either conclusion, and none meets both. *)
let same_premise =
  {|let f = fun u v -> (fun x -> match u with True when x <= 5 -> positive v | False when x <= 5 -> below v x | _ -> True) ?|}
let nested_premises =
  {|let f = fun u v -> (fun x -> match u with y when x <= 5 -> positive v | y when x <= 10 -> below v x | _ -> True) ?|}

(* These programs also exclude [-1], each for its own reason. *)
let joint = [
  same_premise; nested_premises;
  (* A bound on a rational has no complement among the atoms. *)
  {|datatype Gate : num
datacons High : ∀z[0 ≤ z]. Gate z
datacons Other : ∀z. Gate z
let f = fun u -> (fun x -> match u with High -> positive x | Other -> True) ?|};
  (* The two index equations say the same in different words. *)
  {|datatype Gate : int
datacons Zero : Gate 0
datacons Twice : ∀n[2 n = 0]. Gate n
let f = fun u v -> (fun x -> match u with Zero when x <= 5 -> positive v | Twice when x <= 5 -> below v x | _ -> True) ?|};
  (* One of the last two premises always holds, and neither follows from the
     first. *)
  {|let f = fun u v w -> (fun x -> match u with y when x <= 5 && w <= 0 -> below v x | y when x <= 5 && u <= 0 -> positive v | y when x <= 5 && 1 <= u -> positive v | _ -> True) ?|};
  {|let f = fun u v w -> (fun x -> match u with y when x <= 5 && w <= 0 -> below v x | y when x <= 5 && u <= w -> positive v | y when x <= 5 && w <= u -> positive v | _ -> True) ?|};
]

(* Fillings that use the variables in the scope of a hole, and whether they fit,
   so that the report is "any type" (#1152). *)
let uses_k = ["k"; "(k, k)"]

(* [a7 1] reaches [g] along [2 ^ 7] paths, and so does [b7 1]. *)
let many_paths result =
  "let f = fun u -> let rec g = fun k -> (fun z -> ?) in \
   let rec a0 = fun x -> g x in let rec b0 = fun x -> g x in "
  ^ String.concat "" (List.init 7 (fun i ->
      let pair = Printf.sprintf "fun x -> Two (a%d x, b%d x)" i i in
      Printf.sprintf "let rec a%d = %s in let rec b%d = %s in " (i + 1) pair (i + 1) pair))
  ^ "let _ = Two (a7 1, b7 1) in " ^ result

let equal_types = {|datatype Eq : type * type
datacons Refl : ∀a. Eq (a, a)
|}

let scopes = [
  "results that must agree",
  {|let f = fun u -> let rec g = fun k -> (fun z -> ?) in Two (g 1, g True)|}, uses_k, false;
  "results that agree in another function",
  {|let f = fun u -> let rec g = fun k -> (fun z -> ?) in let rec h = fun x -> Two (g x, g 1) in h True|}, uses_k, false;
  (* Only [h] can still name the parameter of [g]. *)
  "a local function that returns the parameter",
  {|let f = fun u -> let rec g = fun k -> let rec h = fun x -> k in (fun k -> ?) in Two (g 1, g True)|}, ["h"], false;
  (* The recursive call makes [k] a boolean, and the other call an integer. *)
  "a recursive call and another call",
  {|let rec g = fun k -> fun u -> let _ = g 1 True in match u with True -> ? | False -> g True u|}, uses_k, false;
  (* The parameter [x] can be an integer. *)
  "a call with an open type",
  {|let f = fun u -> let rec g = fun k -> (fun z -> ?) in fun x -> Two (g x, g 1)|}, uses_k, true;
  "a function called at two types",
  {|let f = fun u -> let rec g = fun k -> (fun z -> ?) in let rec h = fun x -> let _ = g x in 0 in (h 0, h True)|}, uses_k, true;
  (* [k] would make the local signature's [a] an integer. *)
  "a call at a local signature's type",
  {|let f = fun u -> let rec g = fun k -> (fun z -> ?) in let rec m : ∀a. a → Bool = fun v -> let _ = Two (g 1, g v) in True in True|}, uses_k, false;
  "calls at two types of a local signature",
  {|let f = fun u -> let rec g = fun k -> (fun z -> ?) in let rec m : ∀a, b. a → b → Bool = fun v w -> let _ = Two (g w, g v) in True in 0|}, uses_k, false;
  (* The type of [x] cannot be [a], which is bound inside [m]. *)
  "a local signature's type and a variable outside it",
  {|let f = fun u -> let rec g = fun k -> (fun z -> ?) in fun x -> let rec m : ∀a. a → Bool = fun v -> let _ = Two (g x, g v) in True in x|}, uses_k, false;
  (* The precondition of [m] makes [b] a pair of the escaping [a]. *)
  "a local signature with a precondition and a variable outside it",
  {|let f = fun u -> let rec g = fun k -> (fun z -> ?) in fun x -> let rec m : ∀a, b[b = (a, a)]. a → b → Bool = fun v w -> let _ = Two (g x, g v) in True in x|}, uses_k, false;
  "results that must agree beside a precondition",
  {|let f = fun u -> let rec g = fun k -> (fun z -> ?) in let rec m : ∀a, b[b = (a, a)]. a → b → Bool = fun v w -> True in Two (g 1, g True)|}, uses_k, false;
  "results that must agree beside a precondition on an outer type",
  {|let f : ∀a. a → Bool = fun u -> let rec g = fun k -> (fun z -> ?) in let rec m : ∀b[b = (a, a)]. b → a = fun y -> u in let _ = Two (g 1, g True) in True|}, uses_k, false;
  "a lone call at a local signature's type",
  {|let f = fun u -> let rec g = fun k -> (fun z -> ?) in let rec m : ∀a. a → Bool = fun v -> let _ = Two (g v, g v) in True in True|}, uses_k, true;
  "calls that reach a written type through another function",
  {|let f : ∀a. a → Bool = fun u -> let rec g = fun k -> (fun u -> ?) in let rec h = fun x -> Two (g u, g x) in let _ = h True in True|}, uses_k, false;
  "many paths to a call, and results that must agree", many_paths "Two (g 1, g True)", uses_k, false;
  "many paths to a call, and results that agree", many_paths "Two (g 1, g 1)", uses_k, true;
  (* With [_], filling [x] makes [a] an integer. *)
  "a flexible signature",
  {|let f : ∀a[_]. a → Bool = fun k -> let rec g = fun x -> (fun z -> ?) in let _ = Two (g 1, g k) in True|}, ["k"; "x"], true;
  "a flexible local signature",
  {|let f = fun u -> let rec h : ∀a[_]. a → Bool = fun k -> let rec g = fun x -> (fun z -> ?) in let _ = Two (g 1, g k) in True in h 1|}, ["k"; "x"], true;
  "a flexible local signature at two types",
  {|let f = fun u -> let rec h : ∀a[_]. a → Bool = fun k -> let rec g = fun x -> (fun z -> ?) in let _ = Two (g 1, g k) in True in let _ = h True in h 1|}, ["x"], false;
  (* The two calls of [h] can give its [w] different types. *)
  "calls of a function that hides a type",
  {|let f = fun u -> let rec g = fun k -> (fun z -> ?) in let rec h = fun y -> g (fun w -> w) in let _ = Two (h 1, g (fun x -> match x with True -> False | False -> True)) in Two (h 1, g (fun x -> match x with Two (a, b) -> Two (b, a)))|}, uses_k, true;
  (* The body of [j] makes [x] an integer, though nothing calls [j]. *)
  "a definition that fixes a variable outside it",
  {|let f = fun u -> let rec h = fun x -> let rec g = fun k -> (fun z -> ?) in let rec j = fun y -> let _ = Two (g 1, g x) in y in x in h True|}, uses_k, false;
  "a function composed with itself",
  {|let f = fun u -> let rec g = fun (k as x) -> (fun z -> ?) in let rec h = fun t -> g (g t) in h True|}, ["k"; "(k, x)"], true;
  "a recursive call alone",
  {|let rec g = fun k -> match k with True -> ? | False -> g True|}, uses_k, true;
  "a written type that no use reaches",
  {|let f : ∀a. a → Bool = fun k -> let rec h = (fun z -> ?) in let _ = h in True|}, uses_k, true;
  (* No call can reach the hole. *)
  "a call that contradicts the pattern",
  equal_types ^ {|let f : Eq (Integer 0, Bool) → Bool = fun k -> let h = (function Refl -> ?) in let _ = h k in True|}, uses_k, true;
  (* [r] has the hole's own type. *)
  "a variable of the hole's own type",
  {|let f = fun u -> let rec g = fun k -> let r = g k in let _ = g (fun x -> r) in ? in g 1|}, uses_k, true;
]

(* A function that returns the hole's value, and definitions that double the
   paths from its calls. *)
let limited =
  {|let rec h = fun k -> (fun x -> let _ = neg x in let m = (match u with True -> 0 | False -> 0) in x) ? in |}
let doubled ?(argument = "k") ?(pair = "Two ") n =
  sp "let rec a0 = fun k -> h %s in let rec b0 = fun k -> h %s in " argument argument
  ^ String.concat "" (List.init n (fun i ->
      let both = sp "fun k -> %s(a%d k, b%d k)" pair i i in
      sp "let rec a%d = %s in let rec b%d = %s in " (i + 1) both (i + 1) both))

let unread_result =
  "unavailable: hole requirement depends on an unresolved branch"

(* Five doublings pass the limit on the calls that the compiler follows, and four
   do not. The pairs ask nothing of the hole. *)
let integer_result = {|let f = fun u -> let rec h = fun k -> (fun x -> let _ = neg x in x) ? in |}
let paired ?argument n = doubled ?argument ~pair:"" n

(* Programs that ask something of the hole past that limit (#1334), each with a
   filling that inference refuses and one that it accepts. Reports before
   #1334 admitted both. *)
let past_the_limit = [
  integer_result ^ paired 5 ^ "let m = fun s -> Two (h 0, h 1) in 0", "k", "zero";
  (* No call changes an argument here. *)
  {|let f = fun u -> let rec h = fun () -> (fun x -> let _ = neg x in x) ? in |}
  ^ paired ~argument:"()" 5 ^ "let rec c = fun x -> positive (h ()) in 0", "minus", "zero";
  (* The patterns of [q] give one type two shapes that have variables of their
     own, so the check of the scope does not tell which types the hole can have. *)
  {|datatype Shape : type
datacons Couple : ∀a, b. Shape (a, b)
datacons Arrow : ∀a, b. Shape (a → b)
let f = fun u -> let rec q = fun t y -> (match t with Couple -> y | Arrow -> y) in let rec h = fun () -> ? in |}
  ^ paired ~argument:"()" 5 ^ "let _ = h () + 1 in 0", "True", "zero";
  (* The arms of [q] fix its type in different ways (#1358). With [k] in the
     hole, the calls of [h] give one type two indices. *)
  {|let f = fun u -> let rec q = fun t y -> (match t with TBool -> y | TInt -> y) in let rec h = fun k -> ? in |}
  ^ paired 5 ^ "let m = fun s -> Two (h 0, h 1) in 0", "k", "zero";
]

(* The arm for [TBool] fixes the type of [x], and its two calls need that only
   together (#1358). Inference accepts [k] in the second program alone. *)
let calls_together_refused =
  {|let f : ∀a. Tag a → a → Bool = fun s x -> let rec g = fun k -> fun z -> ? in let _ = Two (g 1, g True) in let rec h = fun y -> x in let rec b = fun y -> True in match s with TBool -> (let _ = Two (h (), b ()) in True) | TInt -> True|}
let later_use = "unavailable: hole requirement depends on a later use of its result"

(* Two results of [h] have one type (#1399). In the first list, [k] would give
   them two indices, so it does not fit, though [0] does. Inference sees that in
   the numbers, or in the types where the callers choose the indices. In the
   second list [k] fits. *)
let two_indices = [
  (* The program of the issue. *)
  {|let f = fun u -> let rec h = fun k -> ? in let m = fun s -> Two (h 0, h 1) in 0|}, later_use, Out_of_range;
  {|let f = fun u -> let rec h = fun k -> ? in Two (h u, h (u + 1))|}, local_result, Out_of_range;
  {|let f = fun u -> let rec h = fun k -> (?, 0) in Two (h (Any 0), h (Any 1))|}, local_result, Out_of_range;
  {|let f = fun u -> let rec h = fun k -> ? in match u with True -> h 0 | False -> h 1|},
  unread_result, Out_of_range;
  {|let f = fun u -> let rec h = fun k -> ? in match u with y when u <= 0 -> h 0 | _ -> h 1|},
  unread_result, Out_of_range;
  (* The index differs only at the calls of [m]. *)
  {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun y -> h y in Two (m 1, m 2)|},
  local_result, Out_of_range;
  {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun y -> Two (h y, h 0) in (m 0, m 1)|},
  local_result, Out_of_range;
  (* The callers choose [n] and [m]. *)
  {|let f : ∀n, m. Integer n → Integer m → Bool = fun u v -> let rec h = fun k -> ? in let _ = Two (h u, h v) in True|},
  local_result, Mismatch;
  {|let f : ∀n, m[n = m + 1]. Integer n → Integer m → Bool = fun u v -> let rec h = fun k -> ? in let _ = Two (h u, h v) in True|},
  local_result, Out_of_range;
  {|let f = fun u -> let rec h = fun k -> ? in let rec m : ∀n. Integer n → Bool = fun v -> let _ = Two (h v, h 0) in True in True|},
  later_use, Mismatch;
  (* Each arm needs one index for two numbers. *)
  gate ^ {|let f = fun u -> let rec h = fun k -> ? in match u with Zero -> Two (h 0, h 1) | One -> Two (h 1, h 0)|},
  unread_result, Out_of_range;
  gate ^ {|let f : ∀n. Integer n → Gate n → Bool = fun u s -> let rec h = fun k -> ? in let p = h u in let q = h 1 in match s with Zero -> (let _ = Two (p, q) in True) | One -> True|},
  unread_result, Out_of_range;
  (* The other calls and definitions do not hide the ones in the arm. *)
  gate ^ {|let f = fun u -> let rec h = fun k -> ? in match u with Zero -> (let p = h 0 in let q = h 1 in Two (p, q)) | One -> Two (h 0, h 0)|},
  unread_result, Out_of_range;
  gate ^ {|let f : ∀n. Integer n → Gate n → Bool = fun u s -> let rec h = fun k -> ? in let p = h u in let q = h 1 in let _ = (match s with Zero -> (let _ = Two (p, q) in True) | One -> True) in let rec m = fun x -> x in True|},
  unread_result, Out_of_range;
  (* The rest of the program asks something of the index of [u]: a bound, an
     equation that defines no integer, or the premises of an arm. *)
  {|let f = fun u -> let rec h = fun k -> ? in let _ = positive u in Two (h u, h minus)|},
  local_result, Out_of_range;
  {|let f = fun u -> let rec h = fun k -> ? in let _ = Two (2 * u, 0) in Two (h u, h 1)|},
  local_result, Out_of_range;
  gate ^ {|let f = fun u -> let rec h = fun k -> ? in match u with Zero -> (let _ = Two (h u, h One) in True) | One -> True|},
  unread_result, Out_of_range;
  {|let f = fun u -> let rec h = fun k -> ? in match u with w when u <= 0 -> (let _ = Two (h u, h 1) in True) | _ -> True|},
  unread_result, Out_of_range;
  {|let f = fun u -> let rec h = fun k -> ? in let p = h u in let q = h 1 in match u with w when u <= 0 -> (let _ = Two (p, q) in True) | _ -> True|},
  unread_result, Out_of_range;
  (* With [k] no value reaches the first arm. *)
  {|let f = fun u -> let rec h = fun k -> ? in let _ = Two (h u, h 1) in match u with w when u <= 0 -> True | _ -> True|},
  local_result, Mismatch;
  (* Without [0 ≤ n], the guard does not equate [n] with [0]. *)
  {|let f : ∀n. Integer n → Bool = fun u -> let rec h = fun k -> ? in match u with w when u <= 0 -> (let _ = Two (h u, h 0) in True) | _ -> True|},
  unread_result, Mismatch;
  (* Each branch of the [ematch] can have an index of its own, but not two. *)
  {|let f = fun u -> let rec h = fun k -> ? in ematch u with True -> Two (h 0, h 1) | False -> Two (h 1, h 1)|},
  unread_result, Out_of_range;
  (* The arms of [q] contradict each other's types. *)
  {|let f = fun u -> let rec q = fun t y -> (match t with TBool -> y | TInt -> y) in let rec h = fun k -> ? in Two (h 0, h 1)|},
  local_result, Out_of_range;
  (* These two calls are recursive, but nothing returns them. *)
  {|let rec g = fun k -> let _ = Two (g 0, g 1) in ?|}, later_use, Out_of_range;
  (* The loop leaves its report alone, and the calls outside it do not. *)
  {|let f = fun u -> let rec h = fun k -> match u with True -> ? | False -> h (k + 1) in Two (h 1, h 2)|},
  unread_result, Out_of_range;
]
let one_index_each = [
  {|let f = fun u -> let rec h = fun k -> ? in (h 0, h 1)|}, "any type";
  {|let f = fun u v -> let rec h = fun k -> ? in Two (h (u + 1), h v)|}, "any type";
  {|let f = fun u v -> let rec h = fun k -> ? in let _ = Two (h u, h 0) in h v|}, "any type";
  {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun y -> Two (h y, h 0) in m 0|}, "any type";
  {|let f = fun u -> let rec h = fun k -> ? in ematch u with True -> h 0 | False -> h 1|}, "any type";
  {|let f = fun u -> let rec h = fun k -> ? in let rec m = efunction True -> h 0 | False -> h 1 in m u|}, "any type";
  {|let f : ∀n, m[n = m]. Integer n → Integer m → Bool = fun u v -> let rec h = fun k -> ? in let _ = Two (h u, h v) in True|}, "any type";
  (* Each arm returns the index of [u]. *)
  gate ^ {|let f = fun u -> let rec h = fun k -> ? in match u with Zero -> h 0 | One -> h 1|}, "any type";
  gate ^ {|let f : ∀n. Gate n → Integer n → Bool = fun u v -> let rec h = fun k -> ? in match u with Zero -> (let _ = Two (h 0, h v) in True) | One -> True|}, "any type";
  {|let rec g = fun k -> let _ = Two (g 0, g 0) in ?|}, "any type";
  (* [p] and [q] have one index in the arms that need it. *)
  gate ^ {|let f : ∀n. Integer n → Gate n → Bool = fun u s -> let rec h = fun k -> ? in let p = h u in let q = h 0 in match s with Zero -> (let _ = Two (p, q) in True) | One -> True|}, "any type";
  gate ^ {|let f : ∀n, m. Gate n → Gate m → Integer n → Integer m → Bool = fun s t u v -> let rec h = fun k -> ? in let p = h u in let q = h v in match s with Zero -> (match t with Zero -> (let _ = Two (p, q) in True) | One -> True) | One -> True|}, "any type";
  (* The index of [u] can meet what the program asks of it. *)
  {|let f = fun u -> let rec h = fun k -> ? in let _ = positive u in Two (h u, h 1)|}, "any type, 0 ≤ n";
  {|let f = fun u -> let rec h = fun k -> ? in let _ = Two (2 * u, 4) in Two (h u, h 2)|}, "any type";
  gate ^ {|let f = fun u -> let rec h = fun k -> ? in match u with Zero -> (let _ = Two (h u, h Zero) in True) | One -> True|}, "any type";
  {|let f = fun u -> let rec h = fun k -> ? in match u with w when u <= 5 -> (let _ = Two (h u, h 3) in 0) | _ -> 0|}, "any type";
  {|let f = fun u -> let rec h = fun k -> ? in let _ = Two (h u, h 1) in match u with w when u <= 1 -> True | _ -> True|}, "any type";
  (* Two bounds equate the indices. *)
  {|let f : ∀n, m[n ≤ m ∧ m ≤ n]. Integer n → Integer m → Bool = fun u v -> let rec h = fun k -> ? in let _ = Two (h u, h v) in True|}, "any type";
  {|let f : ∀n[0 ≤ n]. Integer n → Bool = fun u -> let rec h = fun k -> ? in match u with w when u <= 0 -> (let _ = Two (h u, h 0) in True) | _ -> True|}, "any type";
]

(* What a call asks through the definition that it calls, or in the scope of an
   opened package (#1420). As in the lists above, [k] fits in the second list
   alone. *)
let asked_at_calls = [
  (* The programs of the issue. *)
  gate ^ {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun s y -> (match s with Zero -> (let _ = Two (h y, h 0) in 0) | One -> 0) in m Zero 1|},
  unread_result, Out_of_range;
  {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun x -> positive x in let _ = m u in Two (h u, h minus)|},
  local_result, Out_of_range;
  gate ^ {|let f = fun s u -> let rec h = fun k -> ? in let p = h 0 in let rec m = fun t -> (match t with Zero -> Two (p, h 0) | One -> Two (p, h 1)) in 0|},
  later_use, Out_of_range;
  {|let f = fun b -> let rec h = fun k -> ? in match b with Packed u -> Two (h u, h 0)|},
  local_result, Out_of_range;
  (* The bound reaches [u] through two calls, or holds only in an arm. *)
  {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun x -> positive x in let rec q = fun x -> m x in let _ = q u in Two (h u, h minus)|},
  local_result, Out_of_range;
  {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun x -> (match x with y when x <= 5 -> positive x | _ -> True) in let _ = m u in Two (h u, h minus)|},
  local_result, Out_of_range;
  (* No [v] is at least 1 and at most -1. *)
  {|let f = fun u v -> let rec h = fun k -> ? in let rec m = fun s x y z -> (match s with t when s <= 5 -> (let _ = below x y in below y z) | _ -> True) in let _ = m 0 1 v u in Two (h u, h minus)|},
  local_result, Out_of_range;
  (* The bound reaches [x] only through what the arm says of its type. *)
  gate ^ {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun s x -> (match s with Zero -> positive x | One -> True) in let _ = m Zero u in Two (h u, h minus)|},
  local_result, Out_of_range;
  (* An arm of the caller, or a bound that it asks for, proves that the call
     reaches the arm. *)
  gate ^ {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun s y -> (match s with Zero -> (let _ = Two (h y, h 0) in 0) | One -> 0) in match u with Zero -> m Zero 1 | One -> 0|},
  unread_result, Gave_up;
  gate ^ {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun s y -> (match s with Zero -> (let _ = Two (h y, h 0) in 0) | One -> 0) in match u with Zero -> m u 1 | One -> 0|},
  unread_result, Gave_up;
  {|let f = fun u v -> let rec h = fun k -> ? in let rec m = fun s x -> (match s with t when s <= 5 -> positive x | _ -> True) in let _ = below v 5 in let _ = m v u in Two (h u, h minus)|},
  local_result, Out_of_range;
  (* What one arm asks for proves that a second call reaches another. *)
  gate ^ {|let f = fun u v -> let rec h = fun k -> ? in let rec m = fun s x -> (match s with Zero -> (let _ = below x 5 in 0) | One -> 0) in let rec q = fun s x -> (match s with t when s <= 5 -> (let _ = positive x in 0) | _ -> 0) in let _ = m Zero v in let _ = q v u in Two (h u, h minus)|},
  local_result, Gave_up;
  (* With [k], [u] is 9. The second arm asks for 9 ≤ v, and the first one,
     which proves that the call reaches it, for v ≤ 5. *)
  gate ^ {|let f = fun u v -> let rec h = fun k -> ? in let rec m = fun s x -> (match s with Zero -> (let _ = below x 5 in 0) | One -> 0) in let rec q = fun s x -> (match s with t when s <= 5 -> (let _ = below x s in 0) | _ -> 0) in let _ = m Zero v in let _ = q v u in Two (h u, h 9)|},
  local_result, Gave_up;
  (* Each of the two calls fits alone. *)
  gate ^ {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun s y -> (match s with Zero -> (let _ = Two (h y, h 0) in 0) | One -> 0) in let _ = m Zero u in m Zero (u + 1)|},
  unread_result, Out_of_range;
  gate ^ {|let f = fun s u -> let rec h = fun k -> ? in let rec m = fun s y -> (match s with Zero -> (let _ = Two (h y, h 0) in 0) | One -> 0) in match s with Zero -> (let _ = m Zero u in m Zero (u + 1)) | One -> 0|},
  unread_result, Gave_up;
  {|let f = fun u v -> let rec h = fun k -> ? in let rec m = fun s x y -> (match s with t when s <= 5 -> below x y | _ -> True) in let _ = m 0 1 v in let _ = m 0 v u in Two (h u, h minus)|},
  local_result, Out_of_range;
  gate ^ {|let f = fun u v -> let rec h = fun k -> ? in let rec m = fun s x y -> (match s with Zero -> (let _ = Two (h x, h y) in 0) | One -> 0) in let rec q = fun s x -> (match s with t when s <= 5 -> positive x | _ -> True) in let _ = q 0 u in let _ = m Zero u minus in 0|},
  unread_result, Gave_up;
  (* [2 * x] is 0. *)
  {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun x -> Two (2 * x, 0) in let _ = m u in Two (h u, h 1)|},
  local_result, Out_of_range;
  (* A [let] opens the package. *)
  {|let f = fun b -> let rec h = fun k -> ? in let Packed u = b in Two (h u, h 0)|},
  local_result, Out_of_range;
  package_functions ^ {|let f = fun u -> let rec h = fun k -> ? in let (c, d) = pk u in Two (h d, h 0)|},
  local_result, Out_of_range;
  (* The package of [pk u] always has a value, so [v] is at least 1. *)
  gate ^ package_functions ^ {|let f = fun s u v -> let rec h = fun k -> ? in let _ = (let (c, d) = pk u in let _ = below 1 v in 0) in match s with Zero -> (let _ = Two (h v, h 0) in 0) | One -> 0|},
  unread_result, Out_of_range;
  (* This one has no value for a negative [u]. *)
  package_functions ^ {|let f = fun u -> let rec h = fun k -> ? in let c = root u in Two (h 1, h minus)|},
  local_result, Out_of_range;
  package_functions ^ {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun x -> (let c = root u in h 1) in Two (m 0, h 0)|},
  local_result, Out_of_range;
  (* The package has a value for some [v], but not for [k]'s -1. *)
  package_functions ^ {|let f = fun v -> let rec h = fun k -> ? in let c = root v in Two (h v, h minus)|},
  local_result, Out_of_range;
  package_functions ^ {|let f = fun v -> let rec h = fun k -> ? in let rec m = fun x -> (let c = root x in let _ = Two (h x, h minus) in 0) in m v|},
  local_result, Out_of_range;
  (* The package of [same u] is no condition. *)
  gate ^ {|external let same : ∀n. Integer n → ∃k[k = n]. Integer k = "fun x -> x"
let f = fun u s v -> let rec h = fun k -> ? in let _ = (match v with y when u <= 2 -> (let c = same u in let _ = Two (h 0, h (v + 1)) in 0) | _ -> 0) in match s with Zero -> below 1 v | One -> True|},
  unread_result, Gave_up;
  package_functions ^ {|external let same : ∀n. Integer n → ∃k[k = n]. Integer k = "fun x -> x"
let f = fun u -> let rec h = fun k -> ? in let _ = (let c = same u in let _ = Two (h c, h 0) in 0) in Two (h u, h 1)|},
  local_result, Out_of_range;
  {|let f = fun b c -> let rec h = fun k -> ? in match b with Packed u -> (match c with Packed v -> let _ = Two (h u, h v) in 0)|},
  local_result, Out_of_range;
  (* The index of [u] would leave the match, in the type of [p] or of [v]. *)
  {|let f = fun b -> let rec h = fun k -> ? in let q = h 0 in match b with Packed u -> let p = h u in let _ = Two (p, q) in 0|},
  later_use, Out_of_range;
  {|let f = fun b -> match b with Packed u -> let rec h = fun k -> ? in let _ = Two (h u, h 0) in 0|},
  local_result, Out_of_range;
  (* Here the search for a type stops without an answer. *)
  {|let f = fun v b -> let rec h = fun k -> ? in match b with Packed u -> Two (h u, h v)|},
  local_result, Gave_up;
  {|let f = fun b -> let rec h = fun k -> ? in match b with Packed u -> h u|},
  later_use, Gave_up;
  (* With [k], [u] is -1, and no value reaches an arm of [m], which nothing calls
     (#1492). *)
  {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun x -> (match u with y when 0 <= u -> 0 | _ -> 0) in let _ = Two (h 0, h (u + 1)) in 0|},
  local_result, Mismatch;
  {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun x -> (match signed u with Natural c -> 0 | Negative -> 0) in let _ = Two (h 0, h (u + 1)) in 0|},
  local_result, Mismatch;
  {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun x -> (match x with y when x <= u && 0 <= x -> 0 | _ -> 0) in let _ = Two (h 0, h (u + 1)) in 0|},
  local_result, Mismatch;
  gate ^ {|let f = fun u s -> let rec h = fun k -> ? in match s with Zero -> (let rec m = fun x -> (match u with y when 0 <= u -> 0 | _ -> 0) in let _ = Two (h 0, h (u + 1)) in 0) | One -> 0|},
  unread_result, Mismatch;
  {|let f = fun u v -> let rec h = fun k -> ? in let rec m = fun x -> (match x with y when 1 <= v -> (match signed u with Natural c -> 0 | Negative -> 0) | _ -> 0) in let _ = Two (h u, h 1) in 0|},
  local_result, Mismatch;
]
(* The call reaches only the arm for [One]. *)
let missed_arm =
  gate ^ {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun s x -> (match s with Zero -> positive x | One -> True) in let _ = m One u in Two (h u, h minus)|}
let allowed_at_calls = [
  gate ^ {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun s y -> (match s with Zero -> (let _ = Two (h y, h 0) in 0) | One -> 0) in m Zero 0|}, "any type";
  {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun x -> positive x in let _ = m u in Two (h u, h 1)|}, "any type, 0 ≤ n";
  gate ^ {|let f = fun s u -> let rec h = fun k -> ? in let p = h 0 in let rec m = fun t -> (match t with Zero -> Two (p, h 0) | One -> Two (p, h 0)) in 0|}, "any type";
  (* The calls lie in arms that exclude each other. *)
  gate ^ {|let f = fun s u -> let rec h = fun k -> ? in let rec m = fun s y -> (match s with Zero -> (let _ = Two (h y, h 0) in 0) | One -> 0) in match s with Zero -> m Zero u | One -> m Zero (u + 1)|}, "any type";
  (* The call reaches only the arm for [One]. *)
  gate ^ {|let f = fun s u v b -> let rec h = fun k -> ? in let rec m = fun s x -> (match s with Zero -> (match b with Packed c -> let _ = Two (h minus, h x) in 0) | One -> 0) in match s with Zero -> 0 | One -> m s minus|}, "any type";
  {|let f = fun b -> let rec h = fun k -> ? in match b with Packed u -> let _ = Two (h u, h u) in 0|}, "any type";
  {|let f = fun b -> let rec h = fun k -> ? in ematch b with Packed u -> h u|}, "any type";
  {|let f = fun b c -> let rec h = fun k -> ? in match b with Packed u -> (match c with Packed v -> let _ = Two (h (u + v), h (v + u)) in 0)|}, "any type";
  (* The callers give the index of [u], or the facts do. *)
  {|let f = fun b -> let rec h = fun k -> ? in match b with Cell u -> let _ = Two (h u, h 0) in 0|}, "any type";
  {|let f = fun b -> let rec h = fun k -> ? in match b with Packed u -> (match u with y when u <= 0 && 0 <= u -> let _ = Two (h u, h 0) in 0 | _ -> 0)|}, "any type";
  (* Where [v] is -1, the package of [root v] has no value. *)
  package_functions ^ {|let f = fun v -> let rec h = fun k -> ? in let rec m = fun x -> (let c = root v in let _ = positive v in 0) in let _ = Two (h v, h minus) in 0|}, "any type";
  package_functions ^ {|let f = fun v -> let rec h = fun k -> ? in let rec m = fun x -> (let c = root v in let _ = Two (h 1, h 0) in 0) in let _ = m 1 in let _ = Two (h minus, h v) in 0|}, "any type";
  package_functions ^ {|let f = fun v -> let rec h = fun k -> ? in let _ = (let c = root v in Two (h v, h 0)) in Two (h v, h minus)|}, "any type";
  (* With [k], [u] is -1. That leaves no value for [Natural], but inference names
     a match whose result is used, and the function that it makes takes any
     [Signed n] (#1492). *)
  {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun x -> (let _ = (match signed u with Natural c -> 0 | Negative -> 0) in 0) in let _ = Two (h 0, h (u + 1)) in 0|}, "any type";
  (* The function takes any [s] too. *)
  {|external let signed_index : ∀n. Signed n → Integer n = "fun x -> x"
let f = fun u -> let rec h = fun k -> ? in let rec m = fun x -> (let _ = (match signed u with s when signed_index s <= -2 -> 0 | Natural c -> 0 | _ -> 0) in 0) in let _ = Two (h 0, h (u + 1)) in 0|}, "any type";
  (* An arm that binds its whole scrutinee does not count: [s] can have any index. *)
  {|external let signed_index : ∀n. Signed n → Integer n = "fun x -> x"
let f = fun u -> let rec h = fun k -> ? in let rec m = fun x -> (let _ = (match signed u with Natural c -> 0 | s -> (let i = signed_index s in match u with _ when i <= -2 -> 0 | _ -> 0)) in 0) in let _ = Two (h 0, h (u + 1)) in 0|}, "any type";
  (* What these arms ask for needs what the scrutinee says: [c] has the index of
     [x], and [u] that of [v]. *)
  {|let f = fun u v -> let rec h = fun k -> ? in let rec m = fun x -> (let _ = (match signed x with Natural c -> (let rec n = fun y -> (match y with z when 0 <= v -> (let _ = Two (h c, h 0) in 0) | _ -> 0) in 0) | _ -> 0) in 0) in 0|}, "any type";
  {|datatype Same : int * int
datacons Refl : ∀n. Same (n, n)
datacons Other : ∀n, m. Same (n, m)
let f : ∀n, m, k. Integer n → Integer m → Integer k → Same (n, m) → Integer 0 = fun u v w e -> let rec h = fun k -> ? in let _ = (match e with Refl -> (let rec n = fun y -> (match y with z when 0 <= w -> (let _ = Two (h u, h v) in 0) | _ -> 0) in 0) | Other -> 0) in 0|}, "any type";
  (* Some value passes each arm. *)
  {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun x -> (match u with y when u <= -1 -> 0 | _ -> 0) in let _ = Two (h 0, h (u + 1)) in 0|}, "any type";
]
(* With [k], [u] is -1, as in [allowed_at_calls]. Here the check lets the scrutinee
   make the arm for [Natural] unreachable, so it withholds these right reports. They
   can come back only with a proof that the function for the match has a type: its arms
   and its one call can ask for different things, and a filling that inference then
   refuses is worse than no report (#1492). *)
let withheld_beside_a_match = [
  {|let f = fun u -> let rec h = fun k -> ? in let _ = (match signed u with Natural c -> 0 | Negative -> 0) in let _ = Two (h 0, h (u + 1)) in 0|};
  {|let f = fun u -> let rec h = fun k -> ? in let _ = Two (h 0, h (u + 1)) in let _ = id (match signed u with Natural c -> positive c | Negative -> True) in 0|};
  {|let f = fun u v -> let rec h = fun k -> ? in let rec m = fun x -> (let _ = (match signed u with Natural c -> (let _ = (match x with y when v <= 2 -> (let _ = Two (h (x + 1), h 0) in 0) | _ -> 0) in 0) | Negative -> 0) in 0) in Two (h minus, h u)|};
]
(* A report says which types the rules allow in the hole, and not what inference
   finds (#1492). Each of these programs has a type with [k] in the hole, though
   inference refuses [k]. The second program of each pair writes the type that
   inference misses, and is then accepted. *)
let typed_by_the_rules = [
  (* The arm for [Zero] needs [y] to be 0, and the call gives [One] and 1. Both
     fit where [y] has the index of [s]. *)
  gate ^ {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun s y -> (match s with Zero -> (let _ = Two (h y, h 0) in 0) | One -> 0) in m One 1|},
  gate ^ {|let f = fun u -> let rec h = fun k -> ? in let rec m : ∀n. Gate n → Integer n → Integer 0 = fun s y -> (match s with Zero -> (let _ = Two (h y, h 0) in 0) | One -> 0) in m One 1|};
  (* Each [n] of at most 0 makes [c] equal 0. *)
  package_functions ^ {|let f = fun v -> let rec h = fun k -> ? in let c = root v in let _ = Two (h c, h 0) in 0|},
  package_functions ^ {|let f : ∀n[n ≤ 0]. Integer n → Integer 0 = fun v -> let rec h = fun k -> ? in let c = root v in let _ = Two (h c, h 0) in 0|};
  (* The arms return 0 where [n] is 0, and 2 where it is 1. *)
  gate ^ {|let f : ∀n, m. Integer n → Integer m → Bool → Gate n → Bool = fun u v b s -> let rec h = fun k -> ? in let _ = (match s with Zero -> (h 0) | One -> (h (u + 1))) in True|},
  gate ^ {|let f : ∀n, m. Integer n → Integer m → Bool → Gate n → Bool = fun u v b s -> let rec h = fun k -> ? in let rec r : ∀n. Integer n → Gate n → Integer (2 n) = fun u s -> (match s with Zero -> (h 0) | One -> (h (u + 1))) in let _ = r u s in True|};
]
(* The argument of [g] decides whether [q] asks for 0 ≤ u, where [u] is around
   [g]. Only the first call makes it ask (#1420). *)
let guard_through_function =
  {|let f = fun u -> let rec h = fun k -> ? in let _ = below u 5 in let rec q = fun s x -> (match s with t when s <= 5 -> positive x | _ -> True) in let rec g = fun s -> q s u in let _ = g 0 in Two (h u, h minus)|}
let guard_missed_through_function =
  {|let f = fun u -> let rec h = fun k -> ? in let _ = below u 5 in let rec q = fun s x -> (match s with t when s <= 5 -> positive x | _ -> True) in let rec g = fun s -> q s u in let _ = g 6 in Two (h u, h minus)|}

(* The calls beneath the package of [root v] need 0 ≤ u, and with [k], [u] is -1.
   So [k] fits only where [v] is negative and the package is empty. In each
   program something outside the package gives [v] such a value (#1420). A bound
   that only a call's arm gives is too much for inference, which then refuses
   [k]. The report stays, since the program asks for no other type. The last
   part is what inference makes of [k]. *)
let empty_packages = [
  gate ^ package_functions ^ {|let f = fun u v -> let rec h = fun k -> ? in let rec q = fun s x -> (match s with Zero -> positive x | One -> True) in let _ = below v u in let _ = (let c = root v in q Zero u) in Two (h u, h minus)|},
  "any type, n ≤ k", Accepted;
  gate ^ package_functions ^ {|let f = fun u v -> let rec h = fun k -> ? in let rec q = fun s x -> (match s with Zero -> positive x | One -> True) in let _ = (let c = root v in q Zero u) in let _ = below v u in Two (h u, h minus)|},
  "any type, n ≤ k", Accepted;
  gate ^ package_functions ^ {|let f = fun u v s -> let rec h = fun k -> ? in let rec q = fun s x -> (match s with Zero -> positive x | One -> True) in let _ = (match s with Zero -> (let _ = below v u in let c = root v in q Zero u) | One -> True) in Two (h u, h minus)|},
  "any type, 0 = n ⟹ k ≤ i", Accepted;
  gate ^ package_functions ^ {|let f = fun u v w -> let rec h = fun k -> ? in let rec q = fun s x -> (match s with Zero -> positive x | One -> True) in let _ = (let c = root w in let _ = below v u in let d = root v in q Zero u) in Two (h u, h minus)|},
  "any type, 0 ≤ n ⟹ k ≤ i", Accepted;
  gate ^ package_functions ^ {|let f = fun u v -> let rec h = fun k -> ? in let rec q = fun s x -> (match s with Zero -> positive x | One -> True) in let rec b = fun s x y -> (match s with Zero -> below x y | One -> True) in let _ = b Zero v u in let _ = (let c = root v in q Zero u) in Two (h u, h minus)|},
  "any type, the definition can ask more of its inputs than is listed here", Out_of_range;
  gate ^ package_functions ^ {|let f = fun u v -> let rec h = fun k -> ? in let rec q = fun s x -> (match s with Zero -> positive x | One -> True) in let rec m = fun s x -> (match s with Zero -> (let _ = Two (h x, h minus) in 0) | One -> 0) in let _ = m Zero v in let _ = (let c = root v in q Zero u) in Two (h u, h minus)|},
  "any type, the definition can ask more of its inputs than is listed here", Out_of_range;
  gate ^ package_functions ^ {|let f = fun u v -> let rec h = fun k -> ? in let rec q = fun s x -> (match s with Zero -> positive x | One -> True) in let rec b = fun s x y -> (match s with Zero -> below x y | One -> True) in let rec g = fun x -> (let c = root v in q Zero u) in let _ = b Zero v u in let _ = g 0 in Two (h u, h minus)|},
  "any type, the definition can ask more of its inputs than is listed here", Out_of_range;
  gate ^ package_functions ^ {|let f = fun u v -> let rec h = fun k -> ? in let rec q = fun s x -> (match s with Zero -> positive x | One -> True) in let rec g = fun x y -> (let c = root x in q Zero y) in let _ = below v u in let _ = g v u in Two (h u, h minus)|},
  "any type, n ≤ k, the definition can ask more of its inputs than is listed here", Gave_up;
  (* The call of [g] shows it, though the bound is on variables around [g]. *)
  gate ^ package_functions ^ {|let f = fun u v -> let rec h = fun k -> ? in let _ = below u 5 in let _ = below v 5 in let rec q = fun s x -> (match s with Zero -> positive x | One -> True) in let rec b = fun s x y -> (match s with Zero -> below x y | One -> True) in let rec g = fun s -> b s v u in let _ = g Zero in let _ = (let c = root v in q Zero u) in Two (h u, h minus)|},
  "any type, k ≤ 5, n ≤ 5, the definition can ask more of its inputs than is listed here", Out_of_range;
  (* No [k] makes 1 equal 0 here, and only what follows [g] shows that the
     package is empty. *)
  gate ^ package_functions ^ {|let f = fun v -> let rec h = fun k -> ? in let rec b = fun s x y -> (match s with Zero -> below x y | One -> True) in let rec g = fun x -> (let c = root v in let _ = Two (h 1, h 0) in 0) in b Zero v minus|},
  "any type, the definition can ask more of its inputs than is listed here", Out_of_range;
]
(* The same programs where nothing outside the package says so. *)
let full_packages = [
  gate ^ package_functions ^ {|let f = fun u v -> let rec h = fun k -> ? in let _ = below u 5 in let _ = below v 5 in let rec q = fun s x -> (match s with Zero -> positive x | One -> True) in let rec b = fun s x y -> (match s with Zero -> below x y | One -> True) in let rec g = fun s -> b s v u in let _ = g One in let _ = (let c = root v in q Zero u) in Two (h u, h minus)|};
  gate ^ package_functions ^ {|let f = fun v -> let rec h = fun k -> ? in let rec b = fun s x y -> (match s with Zero -> below x y | One -> True) in let rec g = fun x -> (let c = root v in let _ = Two (h 1, h 0) in 0) in b One v minus|};
  gate ^ package_functions ^ {|let f = fun u v -> let rec h = fun k -> ? in let rec q = fun s x -> (match s with Zero -> positive x | One -> True) in let _ = (let c = root v in q Zero u) in Two (h u, h minus)|};
  gate ^ package_functions ^ {|let f = fun u v -> let rec h = fun k -> ? in let rec q = fun s x -> (match s with Zero -> positive x | One -> True) in let rec b = fun s x y -> (match s with Zero -> below x y | One -> True) in let _ = b One v u in let _ = (let c = root v in q Zero u) in Two (h u, h minus)|};
  gate ^ package_functions ^ {|let f = fun u v -> let rec h = fun k -> ? in let rec q = fun s x -> (match s with Zero -> positive x | One -> True) in let rec m = fun s x -> (match s with Zero -> (let _ = Two (h x, h minus) in 0) | One -> 0) in let _ = m One v in let _ = (let c = root v in q Zero u) in Two (h u, h minus)|};
  gate ^ package_functions ^ {|let f = fun u v -> let rec h = fun k -> ? in let rec q = fun s x -> (match s with Zero -> positive x | One -> True) in let _ = (let c = root v in let _ = below v u in q Zero u) in Two (h u, h minus)|};
  gate ^ package_functions ^ {|let f = fun u v -> let rec h = fun k -> ? in let rec q = fun s x -> (match s with Zero -> positive x | One -> True) in let rec b = fun s x y -> (match s with Zero -> below x y | One -> True) in let rec g = fun x -> (let c = root v in q Zero u) in let _ = b One v u in let _ = g 0 in Two (h u, h minus)|};
  gate ^ package_functions ^ {|let f = fun u v -> let rec h = fun k -> ? in let rec q = fun s x -> (match s with Zero -> positive x | One -> True) in let rec g = fun x y -> (let c = root x in q Zero y) in let _ = g v u in Two (h u, h minus)|};
  gate ^ package_functions ^ {|let f = fun u v w -> let rec h = fun k -> ? in let rec q = fun s x -> (match s with Zero -> positive x | One -> True) in let _ = (let c = root w in let d = root v in q Zero u) in Two (h u, h minus)|};
  gate ^ package_functions ^ {|let f = fun u v s -> let rec h = fun k -> ? in let rec q = fun s x -> (match s with Zero -> positive x | One -> True) in let _ = (match s with Zero -> (let c = root v in q Zero u) | One -> below v u) in Two (h u, h minus)|};
]
(* A loop keeps its report beside what the program asks of its index. [0] fits
   each of them. *)
let loops_with_bounds = [
  {|let f = fun m -> let rec loop = fun i -> let _ = positive i in match i with j when m <= i -> ? | _ -> loop (i + 1) in loop 0|};
  {|let f = fun m -> let rec check = fun x -> positive x in let rec loop = fun i -> let _ = check i in match i with j when m <= i -> ? | _ -> loop (i + 1) in loop 0|};
  {|let f = fun m b -> let rec loop = fun i -> match i with j when m <= i -> ? | _ -> (match b with Packed u -> let _ = below u u in loop (i + 1)) in loop 0|};
]

(* No goal says all that fits: beneath a pattern that makes one type equal
   another, either type fits (#1399). Inference accepts the first fillings and
   refuses the last one, where there is any. *)
let either_type = [
  (* The programs of the issue. *)
  {|let f = fun u v x -> let m = fun s -> (match s with TBool -> (let _ = Two (?, x) in 0)) in 0|},
  ["x"; "True"], None;
  {|let f : ∀a. a → Tag a → Bool = fun u s -> (fun x -> match s with TBool -> (let _ = (fun b -> b x) (fun z -> Two (z, u)) in True) | TInt -> True) ?|},
  ["True"; "u"], Some "0";
  {|let f = fun u v x -> let m = fun s -> (match s with TBool -> (let _ = Two (?, True) in 0)) in 0|},
  ["True"; "x"], Some "0";
  {|let f = fun u v x -> let m = fun s -> (match s with TBool -> (let _ = Two (?, (x, 0)) in 0)) in 0|},
  ["(x, 0)"; "(True, 0)"], Some "True";
  {|let f = fun u v x -> let m = fun s -> (match s with TBool -> (let _ = Two (?, x) in 0) | _ -> 0) in 0|},
  ["x"; "True"], None;
  (* The hole is all that the arm has. *)
  {|let f = fun u v x -> let m = fun s -> (match s with TBool -> ?) in let _ = Two (m, fun y -> x) in 0|},
  ["x"; "True"], None;
  (* [m] has a scheme, but [k] does not. *)
  {|let f = fun u v x -> let rec m = fun s -> let k = fun t -> (match t with TBool -> (let _ = Two (?, x) in 0)) in 0 in 0|},
  ["x"; "True"], None;
  {|let f : ∀a. a → Bool = fun x -> let m = fun s -> (match s with TBool -> (let _ = Two (?, x) in 0)) in True|},
  ["x"; "True"], Some "0";
  {|let f : ∀a. a → Tag a → Bool = fun u s -> (fun x -> match s with TBool -> (let _ = Two (x, True) in True)) ?|},
  ["True"; "u"], Some "0";
  (* The arm that decides the type lies in an arm of a local definition. *)
  {|let f : ∀a. a → Tag a → Bool = fun u t -> (fun x -> let rec m : ∀b. Tag b → Bool = fun s -> (match s with TBool -> True | TInt -> (match t with TBool -> (let _ = Two (x, u) in True) | TInt -> True)) in True) ?|},
  ["True"; "u"], Some "0";
  {|let f : ∀a. a → Tag a → a = fun u s -> (fun x -> match s with TBool -> x | TInt -> u) ?|},
  ["True"; "u"], Some "0";
  {|let f = fun u s -> (fun x -> match s with TBool -> (let _ = Two (x, u) in True)) ?|},
  ["True"; "u"], None;
  {|let f = fun u -> (fun x -> let rec m = fun s -> (match s with TBool -> (let _ = Two (x, u) in 0)) in 0) ?|},
  ["True"; "u"], None;
  equal_types ^ {|let f : ∀a, b. Eq (a, b) → a → b → Bool = fun e u v -> (fun x -> match e with Refl -> (let _ = Two (x, u) in True)) ?|},
  ["u"; "v"], Some "0";
]

let calls_together =
  {|let f : ∀a. Tag a → a → Bool = fun s x -> let rec g = fun k -> fun z -> ? in let rec h = fun y -> g x in let rec b = fun y -> g True in match s with TBool -> (let _ = Two (h (), b ()) in True) | TInt -> True|}

(* The program of #1210. *)
let beside_package =
  {|let f = fun u -> (fun x -> let k = efunction y -> x in let q = (match u with True -> True | False -> True) in q) ?|}

(** {2 Demands on the hole beside demands on the inputs (#1251)} *)

(* A demand on the integer [x], which can reach [x] through a tuple, a
   constructor, a local function, a package or a choice on [v]. *)
let rec demand g depth x =
  let ask x = pick g [
      sp "positive %s" x; sp "positive (neg %s)" x; sp "below %s 3" x; sp "below 1 %s" x] in
  let on = demand g (depth - 1) in
  if depth = 0 || g.int 3 = 0 then ask x else match g.int 16 with
    | 0 -> sp "(let (a, b) = (%s, 0) in %s)" x (on "a")
    | 1 -> sp "(let (a, b) = (0, %s) in %s)" x (on "b")
    | 2 -> sp "(let q = Any %s in match q with Any z -> %s | None -> True)" x (on "z")
    | 3 -> sp "(let q = Cell %s in %s)" x (on "(content q)")
    | 4 -> sp "(let r = id %s in %s)" x (on "r")
    | 5 -> sp "((fun z -> %s) %s)" (on "z") x
    | 6 -> sp "(let k = fun z -> %s in k %s)" (on "z") x
    | 7 -> sp "(let rec k = fun z -> %s in k %s)" (on "z") x
    | 8 -> sp "(let rec k = fun y -> %s in True)" (on x)
    | 9 -> sp "(match v with True -> %s | False -> True)" (on x)
    | 10 -> sp "(match %s with y when %s <= 5 -> %s | _ -> True)" x x (on x)
    | 11 -> sp "(let k = efunction True -> %s | False -> 0 in let r = k v in %s)" x (on "r")
    | 12 -> sp "(let r = (ematch v with True -> %s | False -> 0) in %s)" x (on "r")
    | 13 -> sp "(let r = root %s in %s)" x (on "r")
    | 14 -> sp "(let k = fun g -> g %s in k (fun z -> %s))" x (on "z")
    | _ -> sp "(match signed %s with Natural k -> %s | Negative -> True)" x (on x)

(* A program that asks something of its hole and something of its input [u]. *)
let beside_an_input g =
  let bind, x = match g.int 6 with
    | 0 -> "let h = Cell ? in ", "(content h)"
    | 1 -> "let h = ? + 1 in ", "h"
    | 2 -> "let rec g = fun k -> ? in let h = g 0 in ", "h"
    | 3 -> "let h = (match v with True -> ? | False -> 0) in ", "h"
    | _ -> "let h = ? in ", "h" in
  let of_hole = sp "let _ = %s in " (demand g 2 x) in
  let of_input = sp "let _ = %s in " (demand g 2 "u") in
  let first, second = if g.int 2 = 0 then of_hole, of_input else of_input, of_hole in
  package_functions ^ sp "let f = fun u v -> %s%s%s0" bind first second

(* The values of [u] that the report [r] admits together with the filling,
   although inference refuses the filled program there. The type [f] of that program says which values it takes, if it has one. It can ask
   for more than the program needs, so inference also tries the program with [u]
   at the value. *)
let left_out ?in_scope ~body source r {text; alternatives; _} types =
  let taken = Option.map (fun types ->
      let _, precondition, f = List.assoc r.Holes.item types in
      let rename = Defs.VarSet.fold (fun v -> Defs.VarMap.add v
                                        (Defs.VNam (Defs.var_sort v, "filled " ^ Defs.var_str v)))
          (Defs.VarSet.union (Terms.fvs_formula precondition) (Terms.fvs_typ f))
          Defs.VarMap.empty in
      Terms.hvsubst_formula rename precondition
      @ same_parameters r (parameter_types body (Terms.hvsubst_typ rename f))) types in
  let shown = List.find_map (function
      | {Holes.name = "u"; scheme = [], _, ty; local = true; _} -> Some ty
      | _ -> None) r.Holes.bindings in
  List.filter (fun value ->
      let at = Option.to_list (Option.map (fun shown ->
          Terms.(Eqty (shown, TCons (CNam "Integer", [num (NumDefs.Cst (value, 1))]),
                       Defs.dummy_loc))) shown) in
      satisfiable (at @ r.given)
      && List.exists (fun (more, ty) -> fits ~values:wide_window r ty (more @ at)) alternatives
      && not (Option.fold ~none:false ~some:(fun taken -> satisfiable (at @ taken)) taken)
      && refused_at ?in_scope ~site:Expression source text ["u", value]) window

(* The same, but it infers the filled program. *)
let left_out_with ?(in_scope = false) ~body source r f =
  let program = if in_scope then filled_in_scope source f.text else filled source f.text in
  let types = match infer_filled program with
    | Accepted, types -> Some (fst types)
    | (Mismatch | Out_of_range | Gave_up), _ -> None in
  left_out ~in_scope ~body source r f types

(* A filling of {!fillings}, which has one type. *)
let constant (label, text, ty) = {label; text; alternatives = [[], ty]}

(** {!judge}, which also refutes a report that leaves out what the program asks
    of [u]. A filling that only the requirements on [u] can exclude tells of such
    a report. The verdict then lists each value of [u] that the report admits and
    inference refuses, as in [u=-1].

    The test cannot see that a requirement holds in one arm only. Where that arm
    is dead, inference refuses the value of [u] all the same. *)
let judge_callers ?(claim = Fun.id) source = match judge ~claim source with
  | None | Some (_, (Refused | Refuses_needlessly | Undecided | Raised _)) as found -> found
  | Some (report, verdict) ->
    let r = claim (Option.get (report_of source)) and body, _ = last_definition source in
    let lost = List.concat_map (fun f -> left_out_with ~body source r (constant f)) fillings
               |> List.sort_uniq compare |> List.map (sp "u=%d") in
    let join names = String.concat " " (names @ lost) in
    Some (report, if lost = [] then verdict else match verdict with
      | Admits names -> Admits (join [names])
      | Excludes names -> Admits_and_excludes (join [], names)
      | Admits_and_excludes (names, excluded) -> Admits_and_excludes (join [names], excluded)
      | _ -> Admits (join []))

(** {2 A report beside another hole (#1528)}

    A report beside another hole is right if each filling that it admits goes with
    some filling of the other hole, and if it excludes no filling that goes with
    one. {!judge_beside} tries two fillings of the other hole: a value of any type,
    which asks nothing, and a package without a value, which can free what follows
    from all that the program asks there (#1421). It takes {!package_functions} to
    declare such a package, and a filling that needs another one goes unseen.

    - A filling of the other hole does not count if the reported hole never runs
      with it. So the package says nothing of a hole inside the [let] that opens it.
    - The report is wrong to admit a filling only if inference refuses it beside
      both. With the package, an arm of what follows can have no value left, which
      is no reason to blame the report.
    - A filling on which inference gives up beside one of the two blames nothing,
      unless it gives up there on every filling.
    - The note {!leaves_out} allows that the report omits what the program asks of
      its inputs. Without the note, the report must state each value of the
      parameter [u] that inference refuses beside both. The note excuses neither an
      admitted filling that fits no input nor an excluded one.
    - A refusal is not judged, since the tool decides whether a hole has a report
      with all that the program asks. *)

(* The programs of one hole that are left when [fills] has filled the other one in
   its ways. It sees the other one as the only [?]. *)
let fill_other fills source =
  let program = match String.split_on_char '?' source with
    | [a; b; c] when String.ends_with ~suffix:other_mark a -> a ^ "?" ^ b ^ "\001" ^ c
    | [a; b; c] when String.ends_with ~suffix:other_mark b -> a ^ "\001" ^ b ^ "?" ^ c
    | _ -> invalid_arg ("HoleFillTest.fill_other: not a marked hole among two in " ^ source) in
  List.map (String.map (function '\001' -> '?' | c -> c)) (fills program)

(* The report on the hole without the mark. *)
let report_beside source = match reports_on source with
  | None -> None
  | Some reports ->
    (match List.sort Holes.compare_reports reports with
     | [first; second] ->
       let before = List.hd (String.split_on_char '?' source) in
       Some (if String.ends_with ~suffix:other_mark before then second else first)
     | rs -> assert_failure (sp "%d reports for %s" (List.length rs) source))

let any = {|external let any : ∀a. () → a = "fun () -> assert false"
|}

(* The second filling is for a hole that the program uses as a function. *)
let values source = [filled_in_scope source "(any ())"; filled source "(fun _ -> any ())"]

(* A package of an integer or of a pair, and a function that returns one. The right
   side of a [let rec] is a value, so it cannot be a package itself. *)
let empties source =
  List.map (filled source)
    ((if rec_binding source = None then ["(root minus)"; "(span four)"] else [])
     @ ["(fun _ -> root minus)"])

let judge_beside ?(claim = Fun.id) source = match report_beside source with
  | None -> None
  | Some r ->
    let r = claim r in
    let report = show_report r in
    let is_accepted (_, _, o, _) = o = Accepted in
    (* What the other hole's filling can decide. The result of a toplevel
       recursive call is part of it. *)
    let reached =
      let program = List.hd (fill_other (fun p -> [replace_hole p "other_filling"]) source) in
      reached_from ["other_filling"; r.Holes.item] (fst (last_definition program)) in
    (* The programs in which some filling of the hole is accepted, each with what its
       fillings show. If there is none, it is the first in which a value of any type
       is accepted, since the other hole's filling is right there, and each
       of the fillings that inference refuses is wrong by itself. The [probe] gives what inference says of a filling
       that no hole takes, and if it accepts that one, the hole never runs. The
       fillings that may fit one of the programs passed over are [undecided]:
       inference gives up on them, or it accepts them but gives up on the [probe].
       Where it gives up on all of them, the other hole's filling is what stops it,
       often one of a wrong type, and it says nothing of this hole's. *)
    let undecided = ref [] in
    let filled_beside ?(enough = fun _ -> false) probe fills =
      let viable = ref None and found = ref [] in
      List.iter (fun program -> if not (enough !found) then
          let program = any ^ program in
          let probed = probe program in
          if probed <> Accepted then
            let results = judge_fillings ~beside:reached ~site:Expression program r in
            if probed <> Gave_up && List.exists is_accepted results then
              found := (program, results) :: !found
            else begin
              if List.exists (fun (_, _, o, _) -> o <> Gave_up) results then
                undecided := List.filter_map (fun (label, _, o, _) ->
                    if o = Gave_up || o = Accepted then Some label else None) results @ !undecided;
              if probed <> Gave_up && !viable = None
                 && fst (infer_filled (filled_in_scope program "(any ())")) = Accepted then
                viable := Some (program, results)
            end)
        (fill_other fills source);
      if !found = [] then Option.to_list !viable else !found in
    let beside_empty () = filled_beside (fun program ->
        fst (infer_filled (filled_in_scope program "(let _ = positive minus in any ())")))
        empties in
    let verdict = match r.Holes.status with
      | Holes.Unavailable _ -> Refused
      | Holes.Unreached | Holes.Unsolved -> assert_failure (sp "%s: %s" source report)
      | Holes.Goal ->
        let beside =
          (* The value is right wherever a function is. *)
          filled_beside ~enough:((<>) []) (fun _ -> Out_of_range) values @ beside_empty () in
        let all = List.concat_map snd beside in
        let labels p = List.sort_uniq compare (List.filter_map (fun (label, _, _, _ as result) ->
            if p result then Some label else None) all) in
        let accepted = labels is_accepted in
        let some_integer = List.exists (fun i -> List.mem i accepted) integers in
        let fits_neither (_, blamed, o, _) =
          (o = Mismatch || o = Out_of_range && some_integer) && Lazy.force blamed in
        let may_fit = labels (fun result -> not (fits_neither result)) in
        let still_lost = List.filter (fun label -> not (List.mem label !undecided)) in
        let lost = still_lost (List.filter (fun label -> not (List.mem label may_fit))
                                 (labels (fun _ -> true))) in
        let lost = if lost = [] then [] else
            let with_dead_arms = InvarGenTTest.with_nodeadcode false beside_empty in
            still_lost (List.filter (fun label -> not (List.exists (fun (l, _, o, _) ->
                l = label && (o = Accepted || o = Gave_up))
                (List.concat_map snd with_dead_arms))) lost) in
        let body, _ = last_definition source in
        let says_all = not (Option.fold r.Holes.incomplete ~none:false
                              ~some:(fun note -> Aux.contains note leaves_out)) in
        let inputs = if not (says_all && List.mem (Some "u") (parameters body)) then [] else
            (* A report of "any type" asks nothing of an index, so the constants
               tell all that it lacks. *)
            let lacks program =
              List.map (fun f -> f.label, lazy (left_out_with ~body program r f))
                (List.map constant fillings)
              @ List.map (fun f -> f.label, lazy (left_out_with ~in_scope:true ~body program r f))
                (if r.Holes.any_type then [] else scoped_fillings program r) in
            let lacks = List.map (fun (program, _) -> lacks program) beside in
            List.concat_map (fun label ->
                if List.mem label !undecided then [] else
                  match List.filter_map (List.assoc_opt label) lacks with
                  | [] -> []
                  | first :: rest -> List.filter (fun value ->
                      List.for_all (fun values -> List.mem value (Lazy.force values)) rest)
                      (Lazy.force first)) accepted |> List.sort_uniq compare in
        compare_names r ~accepted ~lost:(lost @ List.map (sp "u=%d") inputs)
          ~excluded:(labels (fun (_, _, _, excluded) -> excluded)) in
    Some (report, verdict)

(* As {!named}, for {!judge_beside} and with {!package_functions}. The wrong reports
   are all those of the wide sweeps 7/80 and 4242/80. *)
let named_beside = [
  correct, [
    (* #1504: the bound goes with a package for the other hole. The type stays. *)
    {|let f = fun u -> let rec h = ? in let other = (*other*)? in assert num h <= 3; True|},
    "Integer n, " ^ leaves_out, Incomplete;
    {|let f = fun u -> (fun x -> let b = ? in positive u) (*other*)?|}, "any type, 0 ≤ n", Agrees;
    {|let f = fun u -> (fun x -> let b = (*other*)? in positive u) ?|},
    "any type, " ^ leaves_out, Incomplete;
    (* The hole runs only where the other one has a value. *)
    {|let f = fun u -> let a = (*other*)? in let b = ? in positive u|}, "any type, 0 ≤ n", Agrees;
    {|let f = fun u -> (fun x -> let (a, b) = (*other*)? in let _ = positive x in 0) ?|},
    "Integer n, " ^ leaves_out, Incomplete;
    (* Inference asks for [0 ≤ n] with each filling. The note allows the omission. *)
    {|let f = fun u -> (fun x -> let rec g = fun z -> (*other*)? in let b = g 0 in positive u) ?|},
    "any type, " ^ leaves_out, Incomplete;
    (* A filling removes the bound of the last arm, but then the arm is dead. *)
    {|let f = fun u -> (fun x -> let other = (*other*)? in match u with True -> True | False -> positive x) ?|},
    "Integer n, " ^ leaves_out, Incomplete;
    (* The other hole gives [x] its index, and no index of [x] excludes [0]. *)
    {|let f = fun u -> (fun x -> let m = function y when u <= x -> below u ? | _ -> True in let m = function y when x <= 1 -> positive (neg x) | _ -> True in True) (*other*)?|},
    "Integer k, n ≤ k, i ≤ 1 ⟹ 0 ≤ -i", Agrees;
    (* #1527: a filling of the other hole removes the index of the goal. *)
    {|let f = fun u -> (fun x -> let b = (*other*)? in let _ = Two (x, 0) in 0) ?|},
    "Integer n, " ^ leaves_out, Incomplete;
    {|let f = fun u -> let g = fun k -> (match u with True -> ? | False -> let giver = fun _ -> (*other*)? in let other = giver 0 in 0) in let (a, _) = ((g True), 0) in let m = function y when a <= 3 -> True | _ -> False in 0|},
    "Integer n, " ^ decides_arm ^ "; " ^ leaves_out, Incomplete;
    {|let f = fun u v -> (fun x -> match u with Any k -> let other = (*other*)? in (let _ = Two (x, 0) in 0) | None -> 0) ?|},
    "Integer k, " ^ leaves_out, Incomplete;
    {|let rec g = fun u -> let m = fun y -> let other = (*other*)? in (let a = id (g True) in let _ = positive a in let _ = Two (a, 0) in 0) in ?|},
    "Integer k, " ^ leaves_out, Incomplete;
    {|let f = fun u -> let h = ? in let other = (*other*)? in let m = fun y -> (let _ = h 0 in 0) in 0|},
    "Integer n → b, " ^ leaves_out, Incomplete;
    {|let f = fun u -> let h = ? in let other = (*other*)? in let m = fun y -> (let (a, _) = (h, 0) in let _ = Two (a, 0) in 0) in 0|},
    "Integer n, " ^ leaves_out, Incomplete;
    {|let f : ∀n. Integer n → Bool = fun u -> let rec h = ? in let other = (*other*)? in let _ = Two (other, 0) in let _ = Two (h, 0) in True|},
    "Integer k, " ^ leaves_out, Incomplete;
    {|let rec g = fun u -> let m = fun y -> (let _ = (g True) in 0) in let _ = m 0 in (match u with True -> ? | False -> let other = (*other*)? in let _ = Two (other, 4) in 0)|},
    "Integer n, " ^ leaves_out, Incomplete;
    (* #1527: the program asks for [n = 0] before the other hole runs. *)
    {|let f = fun u -> let rec h = Cell ? in let _ = Two (h, Cell 0) in let other = (*other*)? in 0|},
    "Integer n, 0 = n", Agrees;
    {|let f = fun u -> let rec h = Cell (? + 1) in let _ = Two (h, Cell 0) in let other = (*other*)? in let _ = h in 0|},
    "Integer (n + -1), 0 = n", Agrees;
    (* The other hole has the type of [u], and [Signed n] is no package. *)
    {|let f = fun u v -> (fun x -> match u with Natural k -> (assert num x <= 3; 0) | Negative -> let other = (*other*)? in let _ = Two (other, u) in (let _ = positive x in 0)) ?|},
    "Integer k, 0 ≤ n ⟹ k ≤ 3, n ≤ -1 ⟹ 0 ≤ k", Agrees;
  ];
  through_other, [
    (* No [h] lets [u] be 4: it is at most 3, and above 1 the first arm is dead. *)
    {|let f = fun u -> let rec h = (*other*)? in let rec other = ? in assert num h <= 3; let _ = h in let m = function y when h <= 1 -> below u h | _ -> True in True|},
    "any type", Admits "u=4 u=5 u=6 u=7 u=8 u=9 u=10 u=11";
    {|let f = fun u -> let rec h = (*other*)? in let _ = (match u with y when u <= 1 -> (let _ = Two (h, 0) in 0) | _ -> 0) in let _ = h in let m = function y when 0 <= u -> below u h | _ -> let rec other = ? in below h 3 in True|},
    "any type", Admits "u=1 u=4 u=5 u=6 u=7 u=8 u=9 u=10 u=11";
  ];
]

(* The wrong reports of {!named_beside}, for the wide sweeps. *)
let known_beside = List.concat_map (fun (cause, entries) ->
    if cause = correct then [] else
      List.map (fun (source, _, verdict) -> package_functions ^ source, verdict) entries) named_beside

(* Wrong reports, each made from the right one. *)
let claims_beside =
  let without_note r = { r with Holes.incomplete = None } in
  let any_type r =
    { r with Holes.goal = Some (Terms.TVar (Defs.VNam (Defs.Type_sort, "any"))); any_type = true } in
  let input r = Option.get (List.find_map (function
      | {Holes.name = "u"; scheme = _, _, Terms.(TCons (_, [Alien (Num_term t)])); _} -> Some t
      | _ -> None) r.Holes.bindings) in
  let goal r = match r.Holes.goal with
    | Some Terms.(TCons (_, [Alien (Num_term t)])) -> t
    | _ -> assert_failure "a goal that is no integer" in
  let at_most a b = Terms.(A (Num_atom (NumDefs.Leq (a, b, Defs.dummy_loc)))) in
  let four_only r =
    { r with Holes.goal = Some Terms.(TCons (CNam "Integer", [num (NumDefs.Cst (4, 1))])) } in
  let positive_input r = at_most (NumDefs.Cst (0, 1)) (input r) in
  [
    (* The report of #1504 before its last fix. *)
    {|let f = fun u -> let rec h = ? in let other = (*other*)? in assert num h <= 3; True|},
    any_type, Admits "bool fun pair";
    (* No filling here meets both bounds for every [u]. Inference gives up on [True]
       and on the pair beside the package. *)
    {|let f : ∀n. Integer n → Bool = fun u -> let h = ? in let rec other = (*other*)? in assert num h <= u; assert num h <= 3; True|},
    (fun r -> { (any_type r) with Holes.requires = [] }), Admits "-1 0 fun u";
    (* The hole is at most 2. No constant here tells that from 3, but [-u], [4-u],
       [u+1] and [u] do. *)
    {|let f = fun u -> (fun x -> let rec other = (*other*)? in assert num u <= 3; assert num x + 1 <= 3; True) ?|},
    (fun r -> let three = NumDefs.Cst (3, 1) in
      without_note { r with Holes.requires = [at_most (input r) three; at_most (goal r) three] }),
    Admits "u=-3 u=1 u=2 u=3";
    (* Only the package of two integers leaves the input free and takes [p]. *)
    {|let f = fun u -> let _ = u + 1 in let p = (0, 0) in let x = ? in let other = (*other*)? in let _ = Two (x, other) in positive u|},
    (fun r -> without_note { r with Holes.requires = [positive_input r] }), Excludes "-1 0 4 p u u+1";
    (* The index of [b] is at least 0 whatever the other hole is, so the hole runs
       for every [u]. *)
    {|let f = fun u -> (fun x -> let (a, b) = pk x in let c = ? in let _ = c + 1 in let _ = u + 1 in 0) (*other*)?|},
    four_only, Excludes "-1 -b -u 0 4-u max(u,0) u u+1 u-1";
    (* The report and the filled program give [u] types that share no input. *)
    {|let f = fun u -> let _ = positive u in let other = (*other*)? in match signed other with Natural k -> positive ? | Negative -> True|},
    (fun r -> let r = four_only r in
      { r with Holes.bindings = List.map (fun b -> if b.Holes.name <> "u" then b else
          { b with Holes.scheme = [], [], Terms.TCons (CNam "Bool", []) }) r.Holes.bindings }),
    Excludes "-k -other 0 u";
    (* A requirement that the other hole can remove, and one that it cannot. *)
    {|let f = fun u -> let _ = u + 1 in (fun x -> let b = (*other*)? in positive u) ?|},
    (fun r -> without_note { r with Holes.requires = [positive_input r] }),
    Excludes "-1 0 4 bool fun pair u u+1";
    {|let f = fun u -> (fun x -> let b = ? in positive u) (*other*)?|},
    (fun r -> { r with Holes.requires = [] }), Admits "u=-4 u=-3 u=-2 u=-1";
    (* [4] needs an input that [0] does without. *)
    {|let f = fun u -> let rec other = (*other*)? in (fun x -> let _ = positive u in below x u) ?|},
    (fun r -> { r with Holes.requires = [positive_input r] }), Admits "u=0 u=1 u=2 u=3";
    (* The match gives [k] its index, so no filling of the other hole makes this arm
       dead. *)
    {|let f = fun u -> let other = (*other*)? in match signed u with Natural k -> positive ? | Negative -> True|},
    four_only,
    Excludes "-k -u 0 4-k 4-u k k+1 u u+1";
    (* Here a filling can make the arm dead, but [0] does not fit where it runs. *)
    {|let f = fun u -> let other = (*other*)? in match signed other with Natural k -> positive ? | Negative -> True|},
    four_only,
    Excludes "-k -other 0";
  ]

(* The issues' own programs, each with its report as well as its verdict.
   Refusals and correct reports are pinned here too. *)
let named = [
  correct, [
    {|let f = fun u -> let rec g = fun k -> ? in g 1|},
    "any type", Agrees;
    {|let f = fun u -> let rec h = ? in 0|},
    "any type", Agrees;
    {|let f = fun u -> let g = fun k -> ? in g 1 + 1|},
    "Integer (n + -1)", Agrees;
    (* Inference gives up on every filling that fits, so only the report is
       pinned. *)
    {|let rec len = fun k -> match k with True -> ? | False -> let r = len True in r + 1|},
    "Integer n", Unsettled;
    {|let f = fun u -> let _ = positive ? in 0|},
    "Integer n, 0 ≤ n", Agrees;
    (* A recursive result whose use asks nothing (#1099). *)
    {|let f = fun u -> let rec g = fun k -> let _ = (fun x -> 0) (g 0) in ? in g 1|},
    "any type", Agrees;
  ];
  item_use, [
    {|let f = fun u -> let rec g = fun k -> ? in g True + 1|},
    "Integer (n + -1)", Agrees;
    {|let f = fun u -> let rec h = ? in h + 1|},
    "Integer (n + -1)", Agrees;
    (* Inference gives up on the fillings that do not fit, so the verdict alone
       would not notice a report of "any type". *)
    {|let f = fun u -> let rec h = ? in let g = fun b -> b h in g (fun x -> x + 1)|},
    "Integer (n + -1)", Agrees;
    {|let f = fun u -> let g = fun a -> fun b -> b ? in let _ = g 0 (fun x -> positive x) in 0|},
    "Integer n, 0 ≤ n", Agrees;
    (* No type meets both uses, so every filling is a mismatch. *)
    {|let rec g = fun u -> let _ = (g True) 0 in let _ = (g True) + 1 in ?|},
    "unavailable: hole requirement depends on a later use of its result", Refused;
    {|let f = fun u -> let p = ? in assert num p <= 3; 0|},
    "Integer n, n ≤ 3", Agrees;
    {|let f = fun u -> let h = ? in let m = fun y -> positive h in 0|},
    "Integer n, 0 ≤ n", Agrees;
  ];
  callers_choose, [
    {|let f : ∀n. Integer n → Bool = fun u -> let p = ? in assert num p <= 3; True|},
    "Integer k, k ≤ 3", Agrees;
    {|let f : ∀n. Integer n → Bool = fun u -> let p = ? in assert num p <= u; assert num p <= 3; True|},
    "Integer k, k ≤ n, k ≤ 3", Unsettled;
    {|let f = fun b -> match b with Packed u -> let p = ? in assert num p <= 3; True|},
    "Integer k, k ≤ 3", Agrees;
    (* A dead arm restricts the hole as an assertion does (#1153). *)
    {|let f : ∀n. Integer n → Integer 1 = fun u -> (fun x -> match u with y when x <= u -> assert false | _ -> 1) ?|},
    "Integer k, n + 1 ≤ k", Agrees;
  ];
  "#1151: a multiple of the hole", [
    {|let f = fun u -> let p = ? in assert num 3 * p <= 3; 0|},
    "Integer n, 3 n ≤ 3", Agrees;
    {|let f = fun u -> let rec p = ? in let _ = Two (2 * p, 8) in 0|},
    "Integer 4", Agrees;
    {|let f = fun u -> let p = ? in assert num 0 * p <= 3; 0|},
    "Integer n", Agrees;
  ];
  "#1151: a hole under a constructor", [
    {|let f = fun w -> let rec h = Cell ? in let _ = Two (h, Cell 0) in True|},
    "Integer n, 0 = n", Agrees;
    {|let f = fun w -> let rec h = Cell ? in True|},
    "Integer n", Agrees;
    {|let f = fun w -> let rec h = Cell ? in let _ = Two (h, Cell 0) in let _ = Two (h, Cell four) in True|},
    "unavailable: hole requirement depends on a later use of its result", Refused;
  ];
  other_body, [
    {|let f = fun u -> let rec h = fun x -> assert num x <= 3; 0 in let rec p = ? in let _ = h p in 0|},
    "Integer n, n ≤ 3", Agrees;
    (* The bound holds where the helper's own arm runs. *)
    {|let f = fun u -> let rec h = fun x -> match u with y when u <= 10 -> positive x | _ -> True in let rec p = ? in let m = fun z -> h p in 0|},
    "Integer k, n ≤ 10 ⟹ 0 ≤ k", Agrees;
    (* The helper calls itself, and its body states the bound. *)
    {|let f = fun u -> let rec h = fun x -> (match u with True -> positive x | False -> h (x + 1)) in let rec p = ? in let m = fun z -> h p in 0|},
    "Integer n, 0 ≤ n", Agrees;
    {|let f = fun u -> let rec h = fun x -> fun k -> (match u with True -> assert num x <= k; True | False -> h (x + 1) (k + 1)) in let rec p = ? in let m = fun z -> h p 3 in 0|},
    "Integer n, n ≤ 3", Agrees;
    (* The inner call swaps the arguments, so the bound on [y] is in no single
       copy of the body. *)
    {|let f = fun u -> let rec h = fun x -> fun y -> let _ = positive x in h y x in let rec p = ? in let m = fun z -> h 1 p in 0|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
    {|let rec g = fun u -> let rec h = fun x -> fun y -> let _ = positive x in h y x in let m = fun z -> h 1 (g True) in ?|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
    (* The helper's bound is on another argument, and any [p] has a [y]. *)
    {|let f = fun u -> let rec h = fun x -> fun y -> below x y in let rec p = ? in let _ = h p in 0|},
    "Integer n", Agrees;
  ];
  "#1252: refusals that only a filling with a variable explains", [
    {|let f = fun u -> let rec g = fun k -> (fun z -> ?) in Two (g 1, g True)|},
    "unavailable: hole requirement depends on a later use of its result", Refused;
    (* Only [h] can still name the parameter of [g]. *)
    {|let f = fun u -> let rec g = fun k -> let rec h = fun x -> k in (fun k -> ?) in Two (g 1, g True)|},
    "unavailable: hole requirement depends on a later use of its result", Refused;
  ];
  local_call, List.map (fun (source, _) -> source, local_result, Refused) other_local_instances
  @ List.map (fun (source, reason, _, _) -> source, reason, Refused) shared_types
  @ List.map (fun source -> source, local_result, Refused) withheld_right @ [
    (* The chains are the same, and [k] fits. *)
    {|let f = fun u -> let rec g = fun k -> Any ? in let m = fun s -> Two (g 0, g 0) in 0|},
    "Integer n", Agrees;
    {|let f = fun u -> let rec g = fun k -> Any ? in let m = fun s -> let p = g 0 in let q = g 0 in Two (p, q) in 0|},
    "Integer n", Agrees;
    (* The two chains share only the type of [u], which no call chooses. *)
    {|let f = fun u -> let rec g = fun k s -> let _ = Two (?, (s, u)) in 0 in let m = fun s -> g 0 s in let m = fun s -> g True s in 0|},
    "(c, a)", Agrees;
    (* The hole's type has a variable of each function, and [g] is reached both
       before and after [h]. *)
    {|let f = fun u -> let rec h = fun t -> let rec g = fun s -> let _ = Two (?, (Any s, Any t)) in 0 in let m = fun x -> g x in 0 in let m = fun x -> h x in 0|},
    "(Plain k, Plain n)", Agrees;
    (* A result alone is free, also where another value has to share its index. *)
    {|let f = fun u -> let rec g = fun k -> Any ? in let m = fun s -> let _ = g 1 in Two (g 0, s) in 0|},
    "Integer n", Agrees;
    (* No integer comes from a Boolean. *)
    {|let f = fun u -> let rec g = fun k -> ? in let _ = g True + 1 in 0|},
    "Integer n", Agrees;
    {|let f = fun u -> let rec g = fun k -> ? in let rec a = g in let _ = a True + 1 in 0|},
    "Integer n", Agrees;
    (* The alias drops its argument. *)
    {|let f = fun u -> let rec g = fun k -> ? in let rec a = fun x -> g True in let _ = a 0 + 1 in 0|},
    "Integer n", Agrees;
    (* The calls leave the type or the index of the result free. *)
    {|let f = fun u -> let rec g = fun k -> ? in g True|}, "any type", Agrees;
    {|let f = fun u -> let rec g = fun k -> ? in (g 0, g True)|}, "any type", Agrees;
    {|let f = fun u -> let rec g = fun k -> ? + 1 in let _ = g 0 + 1 in 0|},
    "Integer (n + -1)", Agrees;
    {|let rec g = fun k -> let _ = g 0 + 1 in ? + 1|}, "Integer (n + -1)", Agrees;
    {|let f = fun u -> let rec g = fun k -> ? + 1 in let rec h = fun x -> x + 1 in let m = fun y -> h (g 0) in 0|},
    "Integer (n + -1)", Agrees;
    (* A plain function has one type for all its calls. *)
    {|let f = fun u -> let g = fun k -> ? in let _ = g 0 + 1 in 0|}, "Integer n", Agrees;
    (* [k] does not fit, since the two results differ. *)
    {|let rec g = fun k -> let _ = Two (g 0, g 1) in ? + 1|}, other_result, Refused;
    (* [a] and [b] are one result, not two. *)
    {|let rec g = fun v u -> let _ = u + 1 in let b = g True (u + 1) in let rec a = b in let m = function y when a <= 3 -> True | _ -> False in ?|},
    "Integer i, " ^ decides_arm, Incomplete;
    {|let f = fun u -> let rec g = fun k -> ? + 1 in let m = fun s -> Two (g 0, g 1) in 0|},
    local_result, Refused;
    (* The last call's argument has a type of 2^40 parts, which the report must
       not write out. *)
    sp "let f = fun u -> let rec g0 = fun x -> ? in %slet _ = g40 0 + 1 in 0"
      (String.concat "" (List.init 40 (fun i ->
           sp "let rec g%d = fun x -> g%d (x, x) in " (i + 1) i))),
    local_result, Refused;
    (* The call passes the same argument, so the hole has its type. *)
    {|let rec g = fun u -> let _ = positive u in let a = g u in let _ = Two (a, 0) in ?|},
    "Integer 0", Agrees;
  ];
  "#1334: more calls than the compiler follows",
  List.map (fun (source, _, _) -> source, unread_result, Refused) past_the_limit @ [
    (* Without the last call of the first program, [Integer n] would be right.
       The compiler cannot tell the two apart. *)
    integer_result ^ paired 5 ^ "0", unread_result, Refused;
    integer_result ^ paired 4 ^ "0", "Integer n", Agrees;
    (* The check of the scope reads all the calls. *)
    {|let f = fun u -> let rec h = fun k -> ? in |} ^ paired 5 ^ "0", "any type", Agrees;
    (* It does so too where two patterns fix a type in different ways (#1358). *)
    {|let f = fun u -> let rec q = fun t y -> (match t with TBool -> y | TInt -> y) in let rec h = fun () -> ? in |}
    ^ paired ~argument:"()" 5 ^ "let _ = h () + 1 in 0",
    "unavailable: hole requirement depends on a later use of its result", Refused;
    {|let f = fun u -> let rec q = fun t y -> (match t with TBool -> y | TInt -> y) in let rec h = fun k -> ? in |}
    ^ paired 5 ^ "let m = fun s -> Two (h 0, h 0) in 0", "any type", Agrees;
  ];
  other_call, List.map (fun (source, _) -> source, other_result, Refused) other_instances @ [
    (* The report shows [a : Integer n], and [a + 1] fits too. *)
    {|let rec g = fun u -> let a = g True in let _ = a + 1 in ?|},
    "Integer k", Agrees;
    {|let rec g = fun u -> let a = g True in let _ = positive a in ?|},
    "Integer k, 0 ≤ k", Agrees;
    {|let rec f = fun u -> let rec g = fun k -> let a = f True in let _ = a + 1 in ? in g True|},
    "Integer i", Agrees;
    (* The precondition on [v] leads from the recursive call to the outer one. *)
    {|let rec g = fun u v -> let _ = positive v in let a = g True v in let _ = a + 1 in ?|},
    "Integer i", Agrees;
    (* A Boolean gives no integer, and [v] has the same type in the call. *)
    {|let rec g = fun u -> let _ = positive (g True) in ?|},
    "Integer n, 0 ≤ n", Agrees;
    {|let rec g = fun u v -> let _ = below (g True v) v in ?|},
    "Integer i, i ≤ n", Agrees;
    (* Any index fits, so another index of [u] changes nothing. *)
    {|let rec g = fun u -> let _ = u + 1 in let _ = g 0 + 1 in ?|},
    "Integer k", Agrees;
    (* No type in scope at the hole mentions the changed parameter, or it is a
       Boolean at the call. *)
    demands ^ {|let rec g = fun u -> let _ = with_four (g True) in ((fun k -> True), ?)|},
    "Integer 4", Agrees;
    demands ^ {|let rec g = fun u -> let _ = from_bool (g True) in ((fun k -> ?), True)|},
    "Integer 4", Agrees;
    (* A goal cannot say how the results of two calls are related. *)
    {|let rec g = fun u -> let a = g True in let b = g False in let _ = below a b in ?|},
    other_result, Refused;
    {|let rec g = fun u -> let a = g True in let b = g False in let _ = Two (a, b + 1) in ?|},
    other_result, Refused;
    (* The graph does not follow the alias of a local call's result (#1099). *)
    {|let f = fun u -> let rec g = fun k -> let r = g True in let rec a0 = r in let rec a = a0 in let m = function y when 0 <= 1 && a <= 3 -> True | _ -> False in ? in g False|},
    other_result, Refused;
  ];
  "#1252: correct reports that a filling seems to contradict", [
    (* [u + -1] can be negative only where the hole is not evaluated. *)
    {|let f = fun u -> match u with y when 1 <= u -> positive ? | _ -> True|},
    "Integer k, 0 ≤ k", Agrees;
    (* Every [u] is at least 11, so [u + 1] does not fit. *)
    {|let f = fun u -> (fun x -> let _ = (match u with y when u <= 10 -> assert false | _ -> 0) in assert num x <= 3; True) ?|},
    "Integer k, k ≤ 3, 11 ≤ n", Agrees;
    (* The definition's own type does not name the index [n] of [u]. *)
    package ^ {|let f = fun u -> let rec h = ? in assert num h <= 3; let m = fun y -> (let _ = Two (h, u) in 0) in True|},
    "Integer n, n ≤ 3", Agrees;
    (* The requirement relates the hole to [u]. Each integer fits for some [u],
       and those leave no input for the first arm of [m]. *)
    {|let f = fun u -> (fun x -> let m = function y when u <= -1 -> below x 3 | _ -> True in let _ = (match u with y when u <= x -> assert false | _ -> 0) in True) ?|},
    "Integer k, k + 1 ≤ n", Agrees;
    (* [0] fits only where [u] is 0 or less, and the definition takes no such [u]. *)
    {|let f = fun u -> (fun x -> let _ = (match u with y when u <= 0 -> assert false | _ -> 0) in let m = function y when 0 <= u -> below u x | _ -> True in True) ?|},
    "Integer k, 1 ≤ n, n ≤ k", Agrees;
    (* The type is written for every [u] from 0, and [u + -1] fits only those up
       to 4, so inference refuses it. *)
    {|let f : ∀n[0 ≤ n]. Integer n → Bool = fun u -> let rec h = ? in assert num h <= 3; True|},
    "Integer k, k ≤ 3", Agrees;
    (* An odd number has no exact half. Inference accepts [-1] and [u] here, and
       the checker refuses both programs (#147). *)
    half ^ {|let f = fun u -> let _ = half ? in True|},
    "Integer (2 n)", Agrees;
  ];
  package_beside, [
    beside_package,
    "any type", Agrees;
    {|let f = fun u -> (fun x -> let k = efunction y -> x in let q = (match u with True -> positive x | False -> True) in q) ?|},
    "Integer n, 0 ≤ n", Agrees;
    (* The call opens the package. What it finds is any number that is not
       negative, so only the other uses restrict [x]. *)
    {|let f = fun u -> (fun x -> let k = efunction y -> let _ = positive x in x in let r = k True in let _ = positive r in (match u with True -> True | False -> below x 3)) ?|},
    "Integer n, 0 ≤ n, n ≤ 3", Agrees;
    {|let f = fun u -> (fun x -> let k = efunction y -> x in let r = k True in let q = (match u with True -> True | False -> True) in q) ?|},
    "any type", Agrees;
    (* The body of [m] says nothing of what [k] returns. *)
    {|let f = fun u -> (fun x -> let k = efunction y -> let _ = positive x in x in let r = k True in let _ = positive r in let m = fun y -> below x 3 in let q = (match u with True -> True | False -> positive x) in q) ?|},
    "Integer n, 0 ≤ n, n ≤ 3", Agrees;
  ];
  package_choice, [
    {|let f = fun u -> let k = efunction True -> ? | False -> 3 in let r = k True in True|},
    "unavailable: hole requirement depends on an index or a type that inference picked", Refuses_needlessly;
    {|let f = fun u -> let k = efunction True -> ? | False -> True in let r = k True in True|},
    "unavailable: hole requirement depends on an index or a type that inference picked", Refuses_needlessly;
    (* Here the hole is not the content itself. A number fits as well as a
       [Bool], since the package then hides both types. *)
    {|let f = fun u -> (fun x -> let k = efunction True -> x | False -> True in let r = k True in True) ?|},
    "unavailable: hole requirement depends on an index or a type that inference picked", Refuses_needlessly;
    (* With one package around the match, [x] has to be 3. With a package in
       each branch, it can be any number that is not negative. *)
    {|let f = fun u -> (fun x -> let k = efunction y -> (match y with True -> x | False -> 3) in let r = k True in let _ = positive r in x) ?|},
    "unavailable: hole requirement may restrict an index or a type that a caller chooses", Refused;
  ];
  packed_apart_match, [
    (* Inference gives both branches the type of [neg z], and with it the hole. *)
    {|let f = fun u z -> (fun x -> let k = efunction y -> (match y with True -> x | False -> neg z) in let _ = below z 3 in positive (neg z)) ?|},
    "unavailable: hole requirement may restrict an index or a type that a caller chooses",
    Refuses_needlessly;
  ];
  packed_match, [
    (* One package around the match would make [x] 0. With a package in each
       branch, any type fits. The programs where only some fillings refute the
       report are in [escapes]. *)
    {|let f = fun u -> (fun x -> let k = efunction y -> (match y with True -> x | False -> 0) in True) ?|},
    "unavailable: hole requirement depends on an index or a type that inference picked", Refuses_needlessly;
    {|let f = fun u -> (fun x -> let k = efunction y -> (match y with True -> 0 | False -> x) in True) ?|},
    "unavailable: hole requirement depends on an index or a type that inference picked", Refuses_needlessly;
    {|let f : ∀n. Integer n → Bool = fun u -> (fun x -> let k = efunction y -> (match y with True -> x | False -> 0) in True) ?|},
    "unavailable: hole requirement depends on an index or a type that inference picked", Refuses_needlessly;
    {|let f = efunction y -> (match y with True -> ? | False -> 3)|},
    "unavailable: hole requirement depends on an index or a type that inference picked", Refuses_needlessly;
    {|let f = fun u -> (fun x -> let k = efunction y -> (match y with True -> 0 | False -> (match u with True -> x | False -> 0)) in True) ?|},
    "unavailable: hole requirement depends on an index or a type that inference picked", Refuses_needlessly;
    (* Callers choose [a]. *)
    {|let f : ∀a. Bool → a → Bool = fun b z -> (fun x -> let k = efunction y -> (match y with True -> x | False -> z) in True) ?|},
    "unavailable: hole requirement depends on an index or a type that inference picked", Refuses_needlessly;
    (* [u + 1] fits, and it does not have the type of [u]. *)
    {|let f = fun u -> (fun x -> let k = efunction y -> (match y with True -> x | False -> u) in True) ?|},
    "unavailable: hole requirement depends on an index or a type that inference picked", Refuses_needlessly;
    (* No filling refutes the report [Integer 0] that is withheld here. The use
       of what [k] holds makes [x] 0 even with a package in each branch, but the
       constraint does not say so. *)
    {|let f = fun u -> (fun x -> let k = efunction y -> (match y with True -> neg x | False -> x) in let m = fun y -> (let r = k True in let _ = Two (r, 0) in True) in (match u with True -> True | False -> positive x)) ?|},
    "unavailable: hole requirement depends on an index or a type that inference picked", Refused;
    (* These hold whichever way inference packs the match. *)
    {|let f = fun u -> (fun x -> let k = efunction y -> (match y with True -> x | False -> 0) in let _ = below x 0 in positive x) ?|},
    "Integer 0", Agrees;
    {|let f = fun u -> (fun x -> let _ = Two (x, 0) in let k = efunction y -> (match y with True -> x | False -> 3) in True) ?|},
    "Integer 0", Agrees;
    {|let f = fun u -> (fun x -> let k = efunction y -> (match y with True -> x | False -> x) in positive x) ?|},
    "Integer n, 0 ≤ n", Agrees;
    {|let f = fun u -> (fun x -> let k = efunction y -> (match y with True -> (let _ = positive x in x) | False -> x) in True) ?|},
    "Integer n, 0 ≤ n", Agrees;
    (* No package holds the result of this match. *)
    {|let f = fun u -> (fun x -> let k = efunction y -> u in let r = (match u with True -> x | False -> 0) in True) ?|},
    "Integer 0", Agrees;
    {|let f = fun u -> (fun x -> let r = (match u with True -> x | False -> 0) in let k = efunction y -> (match y with True -> 1 | False -> 2) in True) ?|},
    "Integer 0", Agrees;
  ];
  unread_closure, [
    (* Nothing calls [m], and its body states a bound. *)
    {|let f = fun u -> let rec h = fun z -> positive z in (fun x -> let m = fun y -> h x in match (x, 1) with (a, b) -> let _ = neg a in b) ?|},
    "Integer n, 0 ≤ n", Agrees;
    {|let f = fun u -> let rec h = fun z -> positive z in (fun x -> let rec m = fun y -> h x in match (x, 1) with (a, b) -> let _ = neg a in b) ?|},
    "Integer n, 0 ≤ n", Agrees;
    {|let f = fun u -> let rec h = fun z -> positive z in (fun x -> let m = fun y -> h x in match u with y when x <= -5 -> assert false | _ -> 1) ?|},
    "Integer n, 0 ≤ n", Agrees;
    (* So does its dead arm. *)
    {|let f = fun u -> (fun x -> let m = fun y -> (match y with z when x <= 0 -> assert false | _ -> 1) in let b = (match u with True -> positive x | False -> True) in b) ?|},
    "Integer n, 0 ≤ n, 1 ≤ n", Agrees;
    (* [m] has its bound on [y], which has the type of [x] because [m] and [k]
       have one type. *)
    {|let f = fun u -> let rec h = fun z -> positive z in (fun x -> let m = fun y -> h y in let k = fun z -> True in let _ = Two (m, k) in let _ = k x in match (x, 1) with (a, b) -> let _ = neg a in b) ?|},
    "Integer n, 0 ≤ n", Agrees;
    {|let f = fun u -> (fun x -> let m = fun y -> (match y with z when y <= 0 -> assert false | _ -> 1) in let k = fun z -> 1 in let _ = Two (m, k) in let _ = k x in let b = (match u with True -> positive x | False -> True) in b) ?|},
    "Integer n, 0 ≤ n, 1 ≤ n", Agrees;
    (* Here [m] is made outside the call, and the bound is a fact given at the
       hole. *)
    {|let f = fun u -> let rec h = fun z -> positive z in let m = fun y -> h y in (fun x -> let k = fun z -> True in let _ = Two (m, k) in let _ = k x in match (x, 1) with (a, b) -> let _ = neg a in b) ?|},
    "Integer n", Agrees;
    {|let f = fun u -> let rec h = fun z -> positive z in let k = fun z -> True in let _ = Two (h, k) in (fun x -> let _ = k x in match (x, 1) with (a, b) -> let _ = neg a in b) ?|},
    "Integer n", Agrees;
  ];
  two_uses, [
    {|let f = fun u -> let rec h = ? in assert num h + 3 * h <= 3; 0|},
    "Integer n, 4 n ≤ 3", Agrees;
    {|let f = fun u -> let rec h = ? in assert num h + 1 * h <= 3; 0|},
    "Integer n, 2 n ≤ 3", Agrees;
    {|let f = fun u -> let rec h = ? in let m = function y when u <= 10 -> positive (3 * h) | _ -> True in 0|},
    "Integer k, n ≤ 10 ⟹ 0 ≤ 3 k", Agrees;
    (* The two results can differ, as those of [k] do, so no bound on one
       index states this. *)
    {|let f = fun u -> let rec g = fun k -> ? in assert num (g 0) <= g 1; 0|},
    local_result, Refused;
  ];
  refined, [
    (* The goal alone would be "any type", but only [True] keeps the arm. *)
    {|let f = fun u v -> (fun x -> let _ = (match u with TBool -> (let _ = Two (x, True) in 0) | _ -> 0) in 0) ?|},
    refused_arm, Refused;
    {|let f = fun u v -> (fun x -> let _ = (match v with True -> (let _ = x in 0) | False -> 0) in let m = fun s -> (match s with TBool -> (let _ = Two (x, True) in 0) | TInt -> 0) in 0) ?|},
    refused_arm, Refused;
    {|let f = fun u v -> let rec g = fun k -> ? in let m = fun s -> (match s with TBool -> (let _ = Two ((g 0), True) in 0) | TInt -> 0) in 0|},
    refused_arm, Refused;
    {|let f = fun u v -> let h = ? in let m = fun s -> (match s with TBool -> (let _ = Two (h, True) in 0) | TInt -> 0) in 0|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
    (* No arm uses the hole. *)
    {|let f = fun u v -> let rec g = fun k -> ? in let m = fun s -> (match s with TBool -> 0 | TInt -> 0) in 0|},
    "any type", Agrees;
  ];
  "#1358: patterns that fix a type in different ways", [
    (* The call [m TInt] does not enter the arm for [TBool]. *)
    {|let f = fun u -> (fun x -> let rec m = fun s -> (match s with TBool -> (fun z -> 0) x | TInt -> 0) in m TInt) ?|},
    "any type", Agrees;
    (* The definition of [m] still has to type that arm. *)
    {|let f = fun u -> (fun x -> let rec m = fun s -> (match s with TBool -> (let _ = Two (x, True) in 0) | TInt -> 0) in m TInt) ?|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
    {|let f = fun u -> (fun x -> let rec m = fun s y -> (match s with TBool -> (let _ = (fun b -> b x) (fun z -> Two (z, y)) in 0) | TInt -> 0) in m TBool True) ?|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
    {|let f = fun u -> (fun x -> let rec m = fun s -> (match s with TBool -> (let _ = (fun b -> b x) (fun z -> z) in 0) | TInt -> (let _ = (fun b -> b x) (fun z -> Two (z, True)) in 0)) in m TBool) ?|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
    (* [x] is a Boolean in the arm for [TBool], and [h] has its type there. The
       calls of [g] refuse a hole that is filled with [k]. *)
    {|let f : ∀a. Tag a → a → Bool = fun s x -> let rec g = fun k -> fun z -> ? in let _ = Two (g 1, g True) in let rec h = fun y -> x in match s with TBool -> h () | TInt -> True|},
    "unavailable: hole requirement depends on a later use of its result", Refused;
    (* Each arm gives [s] another type at its call, and any filling fits. *)
    {|let f : ∀a. Tag a → Bool = fun s -> let rec g = fun k -> fun z -> ? in match s with TBool -> (let _ = g s in True) | TInt -> (let _ = g s in True)|},
    "any type", Agrees;
    (* Here both calls need one type, also when the hole is filled with [s]. *)
    {|let f : ∀a. Tag a → Bool = fun s -> let rec g = fun k -> fun z -> ? in let _ = (match s with TBool -> g 1 | TInt -> g 1) in True|},
    "any type", Agrees;
    (* The calls of [g] need one type again, but [h ()] is a Boolean only with
       what its arm fixes. *)
    {|let f : ∀a. Tag a → a → Bool = fun s x -> let rec g = fun k -> fun z -> ? in let _ = (match s with TBool -> g 1 | TInt -> g 1) in let rec h = fun y -> x in match s with TBool -> h () | TInt -> True|},
    "any type", Agrees;
    {|let f : ∀a. Tag a → a → Bool = fun s x -> let rec g = fun k -> fun z -> ? in let rec m = fun t -> (match t with TBool -> g t | TInt -> g t) in let rec h = fun y -> x in match s with TBool -> h () | TInt -> True|},
    "any type", Agrees;
    calls_together_refused,
    "unavailable: hole requirement depends on a later use of its result", Refused;
    calls_together, "any type", Agrees;
    (* No arm gives the results of [h] and [b] one type here. *)
    {|let f : ∀a. Tag a → a → Bool = fun s x -> let rec g = fun k -> fun z -> ? in let rec h = fun y -> g x in let rec b = fun y -> g 1 in match s with TBool -> (let _ = Two (h (), b ()) in True) | TInt -> True|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
    (* The hole is in one arm, and what is known there does not hold in the
       other. *)
    {|let f = fun x -> let m = fun s -> (match s with TBool -> (let _ = (fun z -> z) ? in 0) | TInt -> 0) in 0|},
    "any type", Agrees;
    {|let f : ∀a. a → Tag a → Bool = fun u s -> match s with TBool -> ? | TInt -> True|},
    "Bool", Agrees;
    {|let f : ∀a. a → Tag a → a = fun u s -> match s with TBool -> ? | TInt -> u|},
    "Bool", Agrees;
    {|let f = fun u -> let rec m = fun s -> (match s with TBool -> (let _ = below ? u in 0) | TInt -> 0) in 0|},
    "Integer k, k ≤ n", Agrees;
    (* The goal would be [Bool] or the type of [x]. But nothing uses [m], so
       inference can give [s] the type [Tag a] where [x] has the type [a]. Then
       [x] fits, and so does [True]. *)
    {|let f = fun u v x -> let m = fun s -> (match s with TBool -> (let _ = Two (?, True) in 0) | TInt -> 0) in 0|},
    refused_arm, Refused;
    {|let f = fun u v x -> let m = fun s -> (match s with TBool -> (let _ = Two (?, x) in 0) | TInt -> 0) in 0|},
    refused_arm, Refused;
    (* The first arm lets [x] have the type [a] of [u : Tag a], and inference
       takes it. With [x] in the hole, [x] is a Boolean. *)
    {|let f = fun u v -> let rec h = fun x -> (fun s -> (match s with TBool -> (let _ = Two (x, True) in 0) | TInt -> (let _ = Two (?, True) in 0))) u in 0|},
    refused_arm, Refused;
  ];
  "#1399: one type at two indices",
  List.map (fun (source, report, _) -> source, report, Refused) two_indices
  @ List.map (fun (source, report) -> source, report, Agrees) one_index_each @ [
    (* The report of a loop stays, though the loop's own index does not fit. *)
    {|let rec g = fun i m -> match i with j when m <= i -> ? | _ -> g (i + 1) m|},
    "any type", Admits "i i+1 j j+1";
    {|let f = fun u -> let rec h = fun i -> match u with True -> ? | False -> let r = h (i + 1) in r in h 1|},
    "any type", Admits "i i+1";
    {|let f = fun u -> let rec h = fun i -> match u with True -> ? | False -> h 0 in h 1|},
    "any type", Agrees;
  ];
  "#1420: what a definition or an opened package asks at a call",
  List.map (fun (source, report, _) -> source, report, Refused) asked_at_calls
  @ List.map (fun (source, report) -> source, report, Agrees) allowed_at_calls @ [
    missed_arm, "any type, the definition can ask more of its inputs than is listed here", Incomplete;
    (* The value of the package itself does not fit here, but others do. *)
    {|let f = fun b -> match b with Packed u -> ?|}, "any type", Admits "u u+1";
    (* No value of [u] passes the guard. But the arms of a match that inference can
       name do not count, nor does what lies in them (#1492). *)
    {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun x -> (let _ = (match signed u with Natural c when 0 <= u -> 0 | _ -> 0) in 0) in let _ = Two (h 0, h (u + 1)) in 0|}, "any type", Admits "k";
    {|let f = fun u -> let rec h = fun k -> ? in let rec m = fun x -> (let _ = (match signed x with Natural c -> 0 | s -> (match u with _ when 0 <= u -> 0 | _ -> 0)) in 0) in let _ = Two (h 0, h (u + 1)) in 0|},
    "any type", Admits "k";
  ];
  "#1492: right reports withheld beside a match",
  List.map (fun source -> source, local_result, Refuses_needlessly) withheld_beside_a_match;
  "#1492: a filling that has a type which inference does not find",
  List.map (fun (source, _) -> source, "any type", Admits "k") typed_by_the_rules;
  "#1399: a pattern beneath which either of two types fits",
  List.map (fun (source, _, _) -> source, unread_result, Refused) either_type @ [
    (* The type of [s] belongs to the scheme of [m] or to a parameter, or
       something else fixes it. *)
    {|let f = fun u v x -> let rec m = fun s -> (match s with TBool -> (let _ = Two (?, x) in 0)) in 0|},
    "c", Agrees;
    {|let f = fun u v x -> match u with TBool -> (let _ = Two (?, x) in 0)|}, "b", Agrees;
    {|let f = fun u v x -> let m = fun s -> (match s with TBool -> (let _ = Two (?, x) in 0)) in let _ = m u in 0|},
    "b", Agrees;
    {|let f = fun u v x -> let m = fun s -> (match s with TBool -> (let _ = Two (?, x) in 0)) in m TBool|},
    "c", Agrees;
    {|let f : ∀a. a → Tag a → Bool = fun u s -> match s with TBool -> (let _ = Two (?, u) in True)|},
    "Bool", Agrees;
    {|let f : ∀a, b. a → Tag b → Bool = fun u s -> match s with TBool -> (let _ = Two (?, u) in True)|},
    "a", Agrees;
    (* The pattern equates neither side of the goal with another type. *)
    {|let f = fun u v x -> let m = fun s -> (match s with TBool -> positive ?) in 0|},
    "Integer n, 0 ≤ n", Agrees;
    {|let f : ∀a, b. a → Tag b → Bool = fun u s -> (fun x -> match s with TBool -> (let _ = Two (x, u) in True) | TInt -> True) ?|},
    "a", Agrees;
    (* Inference gives [s] the type [Kind (Integer 0)] and never [Kind a]. *)
    {|datatype Kind : type
datacons KZ : Kind (Integer 0)
let f = fun u v x -> let m = fun s -> (match s with KZ -> (let _ = Two (?, x) in 0)) in 0|},
    "c", Agrees;
    {|datatype Kind : type
datacons KZ : Kind (Integer 0)
let f = fun u v x -> let m = fun s -> (match s with KZ -> (let _ = Two (?, 1) in 0)) in 0|},
    "Integer 1", Agrees;
    (* [m] must work for [b = Bool] whatever [a] is, so [u] does not fit. *)
    {|let f : ∀a. a → Bool = fun u -> (fun x -> let rec m : ∀b. Tag b → Bool = fun s -> (match s with TBool -> (let _ = Two (x, True) in True) | TInt -> True) in True) ?|},
    "Bool", Agrees;
    {|let f : ∀a. a → Tag a → Bool = fun u t -> (fun x -> match t with TInt -> (let rec m : ∀b. Tag b → b → Bool = fun s y -> (match s with TBool -> (let _ = Two (x, True) in True) | TInt -> True) in True) | TBool -> True) ?|},
    "Bool", Agrees;
    (* No caller chooses the type of [y]. *)
    {|let f = fun u v x -> let m = fun s y -> (match s with TBool -> (let _ = Two (?, y) in 0)) in 0|},
    "r", Agrees;
    (* Only the type of [u] fits both arms. *)
    {|let f : ∀a. a → Tag a → Bool = fun u s -> (fun x -> match s with TBool -> (let _ = Two (x, u) in True) | TInt -> (let _ = Two (x, u) in True)) ?|},
    "a", Agrees;
    gate ^ {|let f : ∀a, n. a → Tag a → Gate n → Bool = fun u s g -> (fun x -> match g with Zero -> (match s with TBool -> (let _ = Two (x, u) in True) | TInt -> True) | One -> (let _ = Two (x, u) in True)) ?|},
    "a", Agrees;
    (* What is outside the arm fixes the type. *)
    {|let f : ∀a. a → Tag a → Bool = fun u s -> (fun x -> let _ = Two (x, True) in match s with TBool -> (let _ = Two (x, u) in True) | TInt -> True) ?|},
    "Bool", Agrees;
    {|let f : ∀a. a → Tag a → Bool = fun u s -> (fun x -> let _ = Two (x, u) in match s with TBool -> (let _ = Two (x, True) in True) | TInt -> True) ?|},
    "a", Agrees;
    (* [x] has the type of [u] in each instance of [f]. *)
    {|let f = fun u v s -> (fun x -> let _ = Two (x, u) in match s with TBool -> (let _ = Two (x, v) in True)) ?|},
    "a", Agrees;
    (* No value outside the arm has the type that the pattern opens. *)
    {|datatype Pair : type
datacons PBool : ∀b. Pair (b, Bool)
let f : ∀a. a → Pair a → Bool = fun u s -> (fun x -> match s with PBool -> (let _ = Two (x, u) in True)) ?|},
    "a", Agrees;
    equal_types ^ {|let f = fun u v -> let m = fun e -> (match e with Refl -> (let _ = Two (?, u) in 0)) in 0|},
    "a", Agrees;
  ];
  reachable, [
    (* [4] makes the first arm unreachable. *)
    {|let f = fun u -> let p = ? in let m = function y when p <= 3 -> True | _ -> False in 0|},
    "Integer n, " ^ decides_arm, Incomplete;
    (* The guard compares an alias of the hole, which a second definition
       gives the type of the first. *)
    {|let f = fun u -> let rec h = ? in let rec a = h in let m = function y when a <= 3 -> True | _ -> False in 0|},
    "Integer n, " ^ decides_arm, Incomplete;
    {|let f = fun u -> let rec h = fun z -> ? in let rec a = h in let m = function y when a True <= 3 -> True | _ -> False in 0|},
    "Integer n, " ^ decides_arm, Incomplete;
    {|let f = fun u -> let rec h = ? in let rec a = h in let m = function y when a <= y -> True | _ -> False in 0|},
    "Integer n", Agrees;
    {|let f = fun u -> (fun x -> let m = (match x with y when 3 <= x -> True | _ -> False) in m) ?|},
    "Integer n, " ^ decides_arm, Incomplete;
    (* [1] makes the second arm unreachable. *)
    {|let f = fun u -> (fun x -> match u with y when x <= 0 -> assert false | y when 2 <= x -> below x 3 | _ -> True) ?|},
    "Integer n, 1 ≤ n, 2 ≤ n ⟹ n ≤ 3, " ^ decides_arm, Incomplete;
    (* [2] does, because of the bound on [y]. *)
    {|let f = fun u -> (fun x -> let m = fun y -> let _ = below y x in (match y with z when 3 <= y -> True | _ -> False) in let b = (match u with True -> neg x | False -> neg x) in 0) ?|},
    "Integer k, n ≤ k, " ^ decides_arm, Incomplete;
    (* [Negative] does, and no filling below has the hole's type. *)
    {|let f = fun u -> (fun x -> match x with Natural k -> positive u | Negative -> True) ?|},
    "Signed k, 0 ≤ k ⟹ 0 ≤ n, " ^ decides_arm, Unsettled;
    same_premise, "Integer k, k ≤ 5 ⟹ 0 ≤ n, k ≤ 5 ⟹ n ≤ k, " ^ decides_arm, Incomplete;
    nested_premises, "Integer k, k ≤ 5 ⟹ 0 ≤ n, k ≤ 10 ⟹ n ≤ k, " ^ decides_arm, Incomplete;
    {|let rec g = fun u -> let a = id (g True) in let m = function y when a <= 3 -> True | _ -> False in ?|},
    "Integer k, " ^ decides_arm, Incomplete;
    (* A call that only takes the hole as an argument is no such case. *)
    {|let rec g = fun u -> (fun x -> let m = function y when x <= 3 -> True | _ -> False in let _ = g x in True) ?|},
    "Integer n, " ^ decides_arm, Incomplete;
    {|let rec g = fun u -> let p = ? in let m = function y when p <= 3 -> True | _ -> False in let _ = g p in True|},
    "Integer n, " ^ decides_arm, Incomplete;
    (* The program of #1099. *)
    {|let f = fun u -> let rec g = fun k -> let r = g 0 in let rec a0 = r in let rec a = a0 in let m = function y when 0 <= 1 && a <= 3 -> True | _ -> False in ? in g 1|},
    other_result, Refused;
    (* [4] makes the arm of the call unreachable too, and inference then refuses
       it even with dead code allowed. *)
    {|let f = fun u -> let rec h = ? in let m = fun y -> (let rec a = h in let m = function y when a <= 3 -> True | _ -> False in 0) in let m = function y when h <= 1 -> positive (neg h) | _ -> True in True|},
    "Integer n, n ≤ 1 ⟹ 0 ≤ -n, " ^ decides_arm, Incomplete;
    (* The arm needs a note, but no report states the assertion. *)
    {|let f = fun u -> let rec g = fun k -> ? in let _ = (assert num (g 0) <= g 1; 0) in let m = function y when g 0 <= 3 -> True | _ -> False in 0|},
    local_result, Refused;
    (* Each value of the hole leaves some [y] for each arm, and the value cannot
       depend on [y]. *)
    {|let f = fun u -> let p = ? in let m = function y when p <= y -> True | _ -> False in 0|},
    "Integer n", Agrees;
    (* The first arm's requirement makes the inner guard true where [u] is 10,
       and the last arm does not exclude such a [u]. *)
    {|let f = fun u v -> (fun x -> match u with y when u <= 10 -> (assert num x <= 3; 0) | _ -> (let m = function y when x <= 3 -> True | _ -> False in 0)) ?|},
    "Integer k, n ≤ 10 ⟹ k ≤ 3", Agrees;
    {|let f = fun u v -> (fun x -> match u with Any k when k <= 3 -> (let _ = positive (neg x) in 0) | _ -> (let m = function y when x <= 3 -> True | _ -> False in 0)) ?|},
    "Integer k, n ≤ 3 ⟹ 0 ≤ -k", Agrees;
    (* The hole's value can depend on [u]. *)
    {|let f : ∀n[n ≤ 3]. Integer n → Bool = fun u -> (fun x -> match u with y when x <= u -> True | _ -> True) ?|},
    "Integer k, " ^ decides_arm, Incomplete;
    (* The type of [h] has a term for its index, and so has each use (#1268). *)
    {|let f = fun u -> let rec h = ? in let m = function y when h <= 1 -> positive (neg h) | _ -> True in True|},
    "Integer (-n), -n ≤ 1 ⟹ 0 ≤ n, " ^ decides_arm, Incomplete;
    half ^ {|let f = fun u -> let rec h = ? in let m = function y when h <= 1 -> positive (half h) | _ -> True in True|},
    "Integer (2 n), 2 n ≤ 1 ⟹ 0 ≤ n, " ^ decides_arm, Incomplete;
    (* Where [u] is 10, the first requirement makes the second guard true. *)
    {|let f = fun u -> let rec h = ? in let m = function y when u <= 10 -> positive (neg h) | _ -> True in let m = function y when h <= 1 -> positive (neg h) | _ -> True in True|},
    "Integer (-k), -k ≤ 1 ⟹ 0 ≤ k, n ≤ 10 ⟹ 0 ≤ k", Agrees;
    half ^ {|let f = fun u -> let rec h = ? in let m = function y when u <= 10 -> positive (half h) | _ -> True in let m = function y when 0 <= h -> True | _ -> True in True|},
    "Integer (2 k), n ≤ 10 ⟹ 0 ≤ k", Agrees;
  ];
  "#1101: a function with a branch", [
    {|let f = fun u -> (fun x -> match u with True -> positive x | False -> True) ?|},
    "Integer n, 0 ≤ n", Agrees;
    {|let f = fun u -> (fun x -> neg x) ?|},
    "Integer (-n)", Agrees;
    {|let f = fun u -> (fun x -> match u with y when u <= 10 -> positive x | _ -> True) ?|},
    "Integer k, n ≤ 10 ⟹ 0 ≤ k", Agrees;
    {|let f = fun u -> (fun x -> match u with Any k -> positive x | None -> True) ?|},
    "Integer k, 0 ≤ k", Agrees;
    {|let f = fun u -> (fun x -> match u with Natural k -> positive x | Negative -> True) ?|},
    "Integer k, 0 ≤ n ⟹ 0 ≤ k", Agrees;
    (* [v + 1] makes the first arm unreachable. *)
    {|let f = fun u v -> (fun x -> match u with y when x <= v -> positive v | _ -> True) ?|},
    "Integer k, k ≤ n ⟹ 0 ≤ n, " ^ decides_arm, Incomplete;
    {|let f = fun u -> (fun x -> match u with True -> (fun y -> positive x) | False -> (fun y -> True)) ?|},
    "Integer n, 0 ≤ n", Agrees;
  ];
  "#1153: a requirement that can be stated", [
    {|let f = fun u -> (fun x -> match (x, 1) with (a, b) -> positive a) ?|},
    "Integer n, 0 ≤ n", Agrees;
    {|let f = fun u -> (fun x -> let m = (match u with True -> positive x | False -> True) in m) ?|},
    "Integer n, 0 ≤ n", Agrees;
    {|let f = fun u -> (fun x -> match u with y when x <= 0 -> assert false | _ -> 1) ?|},
    "Integer n, 1 ≤ n", Agrees;
    {|let f = fun u -> let rec g = fun k -> let _ = (fun x -> (x, 0)) (g k) in ? in g|},
    "any type", Agrees;
    {|let f = fun u -> let h = ? in let rec g = fun b -> b h in let _ = g (fun x -> x) in 0|},
    "any type", Agrees;
    (* The body of [m] is read where [m] is called. *)
    {|let f = fun u -> (fun x -> let m = fun y -> positive x in let _ = m 0 in let b = (match u with True -> below x 3 | False -> True) in b) ?|},
    "Integer n, 0 ≤ n, n ≤ 3", Agrees;
    (* The bound is on the other component. *)
    {|let f = fun u -> (fun x -> match (x, 1) with (a, b) -> positive b) ?|},
    "any type", Agrees;
    (* A dead arm states what makes it dead, and so does a second one. *)
    {|let f = fun u -> (fun x -> match u with y when 0 <= x -> assert false | _ -> 1) ?|},
    "Integer n, n + 1 ≤ 0", Agrees;
    {|let f = fun u v -> (fun x -> match u with y when x <= 0 -> assert false | y when v <= x -> assert false | _ -> 1) ?|},
    "Integer k, k + 1 ≤ n, 1 ≤ k", Agrees;
    {|let f = fun u v -> (fun x -> match u with y when x <= v -> assert false | _ -> 1) ?|},
    "Integer k, n + 1 ≤ k", Agrees;
    (* The body of a closure that nothing calls states its bounds itself. *)
    {|let f = fun u -> (fun x -> let m = fun y -> positive x in let b = (match u with True -> neg x | False -> neg x) in 0) ?|},
    "Integer n, 0 ≤ n", Agrees;
    (* The inferred precondition of [h] has no bound. *)
    {|let f = fun u -> let rec h = fun z -> z in (fun x -> let _ = h x in match (x, 1) with (a, b) -> positive a) ?|},
    "Integer n, 0 ≤ n", Agrees;
    {|let f = fun u -> |}
    ^ limited ^ {|let rec c = fun k -> below (h True) 3 in 0|},
    "Integer n, n ≤ 3", Agrees;
  ];
  (* With the hole open, inference picks one index for the hole or for an input
     of the definition. A filling can make it pick another. *)
  "#1211: an index that inference picked", [
    {|let f = fun u -> (fun x -> match u with y when x <= u -> assert false | _ -> let _ = positive x in below x 3) ?|},
    "unavailable: hole requirement depends on an index or a type that inference picked", Refused;
    {|let f = fun u -> (fun x -> let m = (match u with y when x <= u -> assert false | _ -> let _ = positive x in below x 3) in m) ?|},
    "unavailable: hole requirement depends on an index or a type that inference picked", Refused;
    {|let f : ∀n[n ≤ 3]. Integer n → Bool = fun u -> let h = ? in let m = function y when u <= -1 -> below u h | _ -> True in let _ = assert num h <= 3; True in True|},
    "unavailable: hole requirement depends on an index or a type that inference picked", Refused;
    {|let f = fun u -> (fun x -> let m = function y when u <= -1 -> positive (neg x) | _ -> True in let m = function y when x <= u -> below u x | _ -> True in True) ?|},
    "unavailable: hole requirement depends on an index or a type that inference picked", Refused;
    (* The report gave the hole the index of [u], and [u + 1] fits. *)
    {|let f = fun u -> (fun x -> assert num u <= x; assert num 2 * x <= 3; True) ?|},
    "unavailable: hole requirement depends on an index or a type that inference picked", Refused;
  ];
  "#1211: an index that the program requires", [
    {|let f = fun u -> (fun x -> match u with True -> positive (neg x) | False -> positive x) ?|},
    "Integer 0", Agrees;
    {|let f = fun u -> (fun x -> let m = (match u with y when 1 <= x -> assert false | _ -> positive x) in m) ?|},
    "Integer 0", Agrees;
    (* Inference picks 0 for [u] too, but nothing else fits the hole. *)
    {|let f = fun u -> (fun x -> let m = function y when x <= u -> below u x | _ -> True in let _ = Two (x, 0) in assert num x <= u; True) ?|},
    "Integer 0", Agrees;
    (* The body of [h] fixes the index of [y], which bounds the hole's. *)
    {|let f = fun u -> let rec h = fun x -> 0 in let y = h 0 in below y ?|},
    "Integer n, 0 ≤ n", Agrees;
    (* The call of [m] has its own copy of the pair pattern. *)
    {|let f = fun u -> (fun x -> let m = fun y -> (let (a, _) = (y, 0) in let _ = positive a in positive (neg a)) in m x) ?|},
    "Integer 0", Agrees;
    (* The pattern only names the parts of the pair. *)
    {|let f = fun u -> (fun x -> let (a, _) = (x, 0) in let _ = positive a in 0) ?|},
    "Integer n, 0 ≤ n", Agrees;
    (* Two arms refine the index [m], which the pattern around them mentions. *)
    {|datatype Kind : type
datacons Zero : Kind (Integer 0)
datacons One : Kind (Integer 1)
datatype Box : type
datacons Box : ∀a. Kind a ⟶ Box (Kind a)
let f : ∀m, k[0 ≤ k ∧ k ≤ m ∧ m ≤ 1]. Integer k → Box (Kind (Integer m)) → Bool = fun u p -> (fun x -> let _ = positive x in match p with Box r -> (match r with Zero -> positive (neg x) | One -> below x 1)) ?|},
    "Integer n, 0 ≤ n, 0 = m ⟹ 0 ≤ -n, 1 = m ⟹ n ≤ 1", Agrees;
    (* The other requirements prove the guard. *)
    {|let f = fun u -> (fun x -> assert num 0 <= x; assert num x <= u; let _ = Two (x, u) in let m = function y when 0 <= u -> positive (neg x) | _ -> True in True) ?|},
    "Integer 0", Agrees;
  ];
  "#1153: uses that must keep their refusal", [
    (* The complement of two comparisons is a disjunction. *)
    {|let f = fun u -> (fun x -> match u with y when x <= 0 && u <= 0 -> assert false | _ -> 1) ?|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
    {|let f = fun u -> (fun x -> match u with y when 0 <= x && x <= 3 -> assert false | _ -> 1) ?|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
    (* A guard would have to make both branches meet the complement. *)
    {|let f = fun u v -> (fun x -> match u with y when x <= 0 -> assert false | _ -> 1) (if ? then u else v)|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
    (* The hole has the type of [u], so "any type" would be wrong. Each constant
       passes because inference gives [u] the type of the filling, and only
       [u + 1] fails. *)
    {|let f = fun u -> let h = ? in let g = fun b -> b h in let _ = g (fun x -> Two (x, u)) in 0|},
    "unavailable: hole requirement depends on a later use of its result", Refused;
    (* [h] has a bound that only its inferred precondition states. *)
    {|let f = fun u -> let rec h = fun x -> positive x in let p = ? in let _ = h p in 0|},
    "unavailable: hole requirement depends on a later use of its result", Refused;
    (* A function that does not take [h] does not take it in a tuple either. *)
    {|let f = fun u -> let rec h = fun x -> positive x in (fun x -> let _ = id (0, fun y -> h x) in 0) ?|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
    (* The search for calls stops at its limit before it reads the bound that
       the same program shows above with fewer definitions. *)
    {|let f = fun u -> |}
    ^ limited ^ doubled ~argument:"True" 5 ^ {|let rec c = fun k -> below (h True) 3 in 0|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
    (* The graph refuses the tuple, and the search stops here too. *)
    {|let f = fun u -> let rec h = fun k -> ? in let _ = (fun x -> (x, 0)) (h 0) in |}
    ^ doubled 5 ^ "0",
    "unavailable: hole requirement depends on an invoked local closure", Refuses_needlessly;
    (* The equations of the two arms of [m] contradict each other, so they do
       not tell which indices are open. Only [True] fits. *)
    {|let f = fun u v -> let rec m = fun s y -> (match s with TBool -> (let _ = Two (y, True) in 0) | TInt -> 0) in (fun x -> let q = (match True with True -> 0 | False -> 0) in let _ = m TInt x in q) ?|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
    (* The hole has the type of [v], as above. *)
    {|let f = fun u v -> (fun x -> let q = (match u with True -> 0 | False -> 0) in let _ = Two (x, v) in q) ?|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
  ];
  "#1251: uses that the constraint of the program answers for", [
    {|let f = fun u -> let h = ? in let g = fun b -> b h in let _ = g (fun x -> positive x) in 0|},
    "Integer n, 0 ≤ n", Agrees;
    {|let f = fun u -> let h = ? in let g = fun b -> b h in let _ = g (fun x -> x) + 1 in 0|},
    "Integer n", Agrees;
    {|let f = fun u -> (fun x -> let m = fun y -> positive x in let _ = m 0 in let _ = id (0, m) in 0) ?|},
    "Integer n, 0 ≤ n", Agrees;
    {|let f = fun u -> (fun x -> match (x, fun y -> positive y) with (a, b) -> b a) ?|},
    "Integer n, 0 ≤ n", Agrees;
    {|let f = fun u -> (fun x -> let m = (match u with True -> x | False -> 0) in positive m) ?|},
    "Integer 0", Agrees;
    (* The program also asks something of [u], and the report says so. *)
    {|let f = fun u -> let h = ? in let _ = positive h in positive u|},
    "Integer k, 0 ≤ n, 0 ≤ k", Agrees;
    {|let f = fun u -> let h = Cell ? in let _ = positive (content h) in let _ = below u 3 in 0|},
    "Integer k, n ≤ 3, 0 ≤ k", Agrees;
    {|let f = fun u v -> let h = ? in let _ = u + v in let _ = Two (2 * u, 3 * v) in positive h|},
    "Integer k, 3 n = 2 i, 0 ≤ k", Agrees;
    {|let f = fun u v -> let h = ? in let _ = (match v with x when 0 <= u -> positive h | _ -> True) in 0|},
    "Integer k, 0 ≤ n ⟹ 0 ≤ k", Agrees;
    {|let f = fun u -> let h = ? in let _ = (match h with Any x -> positive x | None -> True) in 0|},
    "Plain n, 0 ≤ n", Agrees;
    {|let f : ∀n[_]. Integer n → Integer n = fun u -> let h = ? in let _ = positive h in u|},
    "Integer k, 0 ≤ k", Agrees;
    (* The use of a [let rec] has an instance of the hole's type. *)
    {|let f = fun u -> let rec h = ? in let _ = positive h in 0|},
    "Integer n, 0 ≤ n", Agrees;
    (* The graph has a part of what the program asks before it loses the hole. *)
    {|let f = fun u -> let rec h = Any ? in let _ = below u 3 in let _ = (match h with Any x -> (let p = Packed x in match p with Packed z -> True) | None -> True) in 0|},
    "Integer k, n ≤ 3", Agrees;
    (* These patterns open an index of sort [num]. *)
    {|let f = fun u -> let h = Cell ? in let _ = (match h with Cell x -> (assert num x <= 3; 0)) in 0|},
    "Integer n, n ≤ 3", Agrees;
    {|let f = fun u -> let h = ? in let _ = positive h in let q = Cell u in match q with Cell x -> (assert num x <= 3; 0)|},
    "Integer k, n ≤ 3, 0 ≤ k", Agrees;
  ];
  "#1251: demands that a report would leave out", [
    (* The reading has [0 ≤ u] only under the pattern of the pair. *)
    {|let f = fun u -> let h = ? in let (a, b) = (0, u) in let _ = positive h in positive b|},
    "Integer k, 0 ≤ n, 0 ≤ k", Agrees;
    {|let f = fun u -> let h = Cell ? in let (d, e) = u in let _ = positive (content h) in positive d|},
    "Integer k, 0 ≤ n, 0 ≤ k", Agrees;
    (* A local definition asks for [0 ≤ u], whether or not something calls it. *)
    {|let f = fun u v -> let h = ? in let rec g = fun x -> positive u in let _ = positive h in g v|},
    "Integer k, 0 ≤ n, 0 ≤ k", Agrees;
    {|let f = fun u v -> let h = ? in let rec g = fun x -> (match x with True -> let _ = positive u in 0 | False -> g True) in let _ = positive h in 0|},
    "Integer k, 0 ≤ n, 0 ≤ k", Agrees;
    (* The demand is on the hole's own index, which the signature shares with [u]. *)
    {|let f : ∀n[_]. Integer n → Integer n = fun u -> let h = ? in let _ = positive h in h|},
    "unavailable: hole requirement depends on a later use of its result", Refused;
    (* The demand is on a type beneath a pattern: [x] has to be a Boolean. *)
    {|let f = fun s x -> let h = ? in let _ = positive h in match s with TBool -> x | TInt -> True|},
    "unavailable: hole requirement depends on a later use of its result", Refused;
    (* Inference finds what the package holds, and with it what is asked of [u]. *)
    {|let f = fun u v -> let h = ? in let _ = (let k = efunction True -> u | False -> 0 in let r = k v in positive r) in let _ = below 1 h in 0|},
    "unavailable: hole requirement depends on a later use of its result", Refused;
    {|let f = fun u v -> let h = ? in let _ = (let r = (ematch v with True -> u | False -> 0) in positive r) in let _ = below 1 h in 0|},
    "unavailable: hole requirement depends on a later use of its result", Refused;
    {|let f = fun u v -> let rec h = ? in let _ = below 1 h in let _ = (let r = (ematch v with True -> u | False -> 0) in let q = Cell r in positive (content q)) in let _ = below u 3 in 0|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
    (* An equation relates the two inputs. The body of [g], a use of [g], the type
       of [g], a pattern or a condition asks for it. *)
    {|let f = fun u v -> let h = ? in let _ = u + v in let rec g = fun x -> let _ = Two (2 * u, 3 * v) in True in let _ = positive h in g True|},
    "Integer k, 3 n = 2 i, 0 ≤ k", Agrees;
    {|let f = fun u v -> let h = ? in let _ = u + v in let _ = (match v with y when u <= 5 -> (let _ = Two (2 * u, 3 * v) in True) | _ -> True) in positive h|},
    "unavailable: hole requirement depends on a later use of its result", Refused;
    {|let f = fun u v -> let h = ? in let _ = u + v in let rec g = fun x -> 2 * x in let _ = Two (g u, 3 * v) in positive h|},
    "Integer k, 3 n = 2 i, 0 ≤ k", Agrees;
    {|let f = fun u v -> let h = ? in let _ = u + v in let rec g = (2 * u, True) in let _ = Two (g, (3 * v, True)) in positive h|},
    "Integer k, 3 n = 2 i, 0 ≤ k", Agrees;
    {|let f = fun u v -> let _ = u + v in let h = ? in let rec g = (h, 2 * u) in let (a, b) = g in let _ = positive a in let _ = Two (b, 3 * v) in 0|},
    "unavailable: hole requirement depends on a later use of its result", Refused;
    {|let f = fun u v b -> let _ = u + v in let rec m = fun k -> (?, 2 * u) in let h = m True in let _ = (let (c, d) = h in let _ = positive c in let _ = Two (d, v) in True) in let _ = (let rec g = fun x -> fun y -> (let _ = Two (x, y) in True) in g (3 * b) (u + u)) in 0|},
    "Integer l, 3 j = 2 i, 2 i = 3 n, 0 ≤ l", Agrees;
    (* The index of what [pk] gives, the arguments of [g], and an index that
       another demand mentions are not for one demand to define. *)
    {|let f = fun u v -> let _ = u + v in let m = fun k -> Cell ? in let h = m True in let rec g = fun x -> 2 * u in let rec m = fun y -> Two (g y, 3 * v) in positive (content h)|},
    "unavailable: hole requirement depends on a later use of its result", Refused;
    {|external let pk : ∀n. Integer n → ∃k[0 ≤ k]. (Integer n, Integer k) = "fun x -> (x, 0)"
let f = fun u v -> let h = ? in let (c, d) = pk (3 * v) in let _ = Two (c, 2 * u) in positive h|},
    "Integer k, 2 i = 3 n, 0 ≤ k", Agrees;
    {|let f = fun u v w b -> let h = ? in let g = fun x -> Two (x, u + 1) in let _ = g (2 * v) in let r = (match b with True -> 3 * u | False -> w + 1) in positive h|},
    "Integer n, 3 i + 3 = 6 j, 0 ≤ n", Agrees;
    {|let f = fun u v w b -> let _ = u + v in let h = ? in let _ = (match u with y when u <= 5 -> (let _ = Two (Cell (u + v), Cell v) in True) | _ -> True) in let rec g = fun x -> 3 * v in let rec m = fun y -> Two (g y, w + 1) in positive h|},
    "unavailable: hole requirement depends on a later use of its result", Refused;
    (* [h] is [u] only where [u] is at most 1. *)
    {|let f = fun u -> let rec h = ? in match u with y when u <= 1 -> (let _ = Two (h, u) in 0) | _ -> 0|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
    (* The same index inside the goal: [(1, True)] fits as well. *)
    {|let f = fun u -> let rec h = ? in match u with y when u <= 1 -> (let _ = Two (h, (u, True)) in 0) | _ -> 0|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
    {|let f = fun u -> let rec h = ? in match u with y when u <= 1 -> (let _ = Two (h, Cell u) in 0) | _ -> 0|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
    (* A pattern can fix the index too. Here [0] fits. *)
    gate ^ {|let f : ∀n. Gate n → Integer n → Bool = fun s u -> let rec h = ? in match s with Zero -> (let _ = Two (h, u) in True) | One -> True|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
    (* The bound is on what the pattern opens. *)
    {|let f = fun u -> let h = ? in let _ = (match h with Cell x -> (assert num x <= 3; 0)) in 0|},
    "unavailable: hole requirement depends on a later use of its result", Refused;
  ];
  opened_around, List.map (fun (source, report, verdict) ->
      package_functions ^ source, report, verdict) [
    (* The condition keeps the index of [c], since a filling can use [c]. A report
       of [0 ≤ k] alone would exclude [four + neg c] (#1337). *)
    {|let f = fun u -> let c = root u in (fun x -> let (a, b) = span c in let _ = positive x in 0) ?|},
    "Integer k, i ≤ 3 ⟹ 0 ≤ k", Agrees;
    (* With [minus], [root x] has no value and nothing reaches the match (#1337).
       The report can only hint at that. *)
    {|let f = fun u -> let (c, d) = pk u in (fun x -> let _ = positive (neg x) in let a = root c in let b = a in let a = root x in let b = a in let _ = (match u with y when u <= 3 -> (let _ = Two (x, 0) in 0) | _ -> 0) in 0) ?|},
    "Integer (-k), 0 ≤ k, " ^ decides_arm, Incomplete;
    (* The requirement does not speak of the hole. It is a precondition of [f]. *)
    {|let f = fun u -> let (c, d) = pk u in (fun x -> let _ = positive c in 0) ?|},
    "any type, 0 ≤ n", Agrees;
    {|let f = fun u -> let (c, d) = pk u in (fun x -> let (a, b) = pk c in let _ = positive (neg a) in 0) ?|},
    "any type, 0 ≤ -n", Agrees;
    (* The hole decides whether anything is asked of [c], and a report cannot say
       that together with what all values of [c] ask. *)
    {|let f = fun u v -> let c = root u in (fun x -> match v with w when x <= 5 -> below c 3 | _ -> True) ?|},
    "unavailable: hole requirement may restrict an index or a type that a caller chooses",
    Refused;
    (* A caller of [g] can pass it [c], so [y] need not be as large as [u]. *)
    {|let f = fun u -> let c = root u in let rec g = fun y -> (fun x -> below c y) ? in g c|},
    "unavailable: hole requirement may restrict an index or a type that a caller chooses",
    Refuses_needlessly;
    {|let f = fun u -> let (c, d) = span u in (fun x -> let a = root c in let _ = below a 3 in 0) ?|},
    (* [c] is at most 3, so this asks for nothing (#1383). *)
    "any type", Agrees;
  ];
  type_arm, List.map (fun (source, report, verdict) ->
      package_functions ^ source, report, verdict) [
    {|let f = fun u w -> (fun x -> match w with TBool -> positive u | TInt -> True) ?|},
    "any type, a = Bool ⟹ 0 ≤ n", Agrees;
    (* With more code after the match, the graph is no proof that the hole can
       have any type, and the equations of the two arms contradict each other. *)
    {|let f = fun u w -> (fun x -> let _ = (match w with TBool -> positive u | TInt -> True) in 0) ?|},
    "unavailable: hole requirement depends on an unresolved branch", Refuses_needlessly;
    (* The package may have no value, so what inference finds beside it proves
       nothing of the type of [w]. *)
    {|let f = fun u w -> let c = root u in (fun x -> match w with TBool -> below u 3 | TInt -> True) ?|},
    "unavailable: hole requirement depends on an index or a type that inference picked",
    Refuses_needlessly;
    (* The arm asks something of the hole itself. *)
    {|let f = fun u w -> (fun x -> match w with TBool -> positive x | TInt -> True) ?|},
    "unavailable: hole requirement depends on an unresolved branch", Refused;
  ];
  "#1384: a parameter that is not an integer or a Boolean by its type", [
    (* The order index has no part in it: [Signed] has an integer index. *)
    order ^ {|let f : ∀o, p[o ≤ p]. Level o → Level p → Bool = fun l l2 -> flows l ?|},
    "unavailable: hole requirement depends on a call with a parameter that the function's type does not make an integer or a Boolean",
    Refused;
    order ^ {|let f = fun l -> same_level l ?|},
    "unavailable: hole requirement depends on a call with a parameter that the function's type does not make an integer or a Boolean",
    Refused;
    {|external let same_sign : ∀n. Signed n → Signed n → Bool = "fun _ _ -> true"
let f = fun s -> same_sign s ?|},
    "unavailable: hole requirement depends on a call with a parameter that the function's type does not make an integer or a Boolean",
    Refused;
    (* The argument is an integer, but the parameter takes any type. *)
    {|external let need : ∀a, n[0 ≤ n]. a → Integer n → Bool = "fun _ _ -> true"
let f = fun u -> need zero ?|},
    "unavailable: hole requirement depends on a call with a parameter that the function's type does not make an integer or a Boolean",
    Refused;
  ];
]

(* A family draws from a state of its own, so that a change to one leaves the
   others' programs alone. A new compiler may change what [Random] draws or
   the order it evaluates arguments in, and then the lists need their new
   programs. A family that runs dry draws fewer than [count] programs, and one
   of {!costly_families} draws half of them. *)
let programs ~seed ~count ({ name; numeric_guard; generate; _ } as family) =
  let count = if List.memq family costly_families then (count + 1) / 2 else count in
  let state = Random.State.make [| seed; Hashtbl.hash name |] in
  let g = { int = Random.State.int state; numeric_guard } in
  let seen = Hashtbl.create count in
  let rec draw found misses =
    if List.length found = count || misses = 1000 then List.rev found
    else
      let source = generate g in
      if Hashtbl.mem seen source then draw found (misses + 1)
      else (
        Hashtbl.add seen source ();
        draw (source :: found) 0) in
  draw [] 0

(** {2 Cases} *)

let list_entries ~show title = function
  | [] -> []
  | entries ->
    let show_entry (source, verdict) =
      Printf.sprintf "  {|%s|},\n  %s;" source (show verdict) in
    [title ^ ":\n" ^ String.concat "\n" (List.map show_entry entries)]

(* A program that stops the judge must not hide the verdicts on the rest. *)
let judge_each ~raised judge sources =
  List.map (fun source ->
      source, match judge source with
      | judged -> judged
      | exception OUnitTest.OUnit_failure msg -> Some (raised msg)
      | exception exn -> Some (raised (Printexc.to_string exn))) sources

let judge_all judge =
  judge_each ~raised:(fun msg -> Raised msg) (fun source -> Option.map snd (judge source))

let judge_filled site { open_fillings; callers; _ } source =
  judge ~open_fillings ~callers ~site source
let judge_filled_beside _ source = judge_beside source
let judge_filled_callers _ source = judge_callers source
let judge_filled_arms { callers; _ } = judge_arms ~callers
let judge_refused _ source = match report_of source with
  | Some {Holes.status = Holes.Unavailable _; _} -> judge_arms source
  | _ -> None

(* The right side of a [let rec] is a value, and a [match] is not one, also
   under a constructor. Only a function around it makes it one. *)
let can_split source = rec_binding source = None

let disagreements judged =
  List.filter_map (function
      | source, Some verdict when is_disagreement verdict -> Some (source, verdict)
      | _ -> None) judged

let known_entries family = List.concat_map snd family.known

(* Of the seeds tried, 3 reaches the most causes in so few programs. To judge a
   report of {!beside_families} takes the fillings of both holes. *)
let fixed_seed = 3 and fixed_count = 30 and fixed_beside = 10

(** Fails unless the programs' marks are [marks] and their disagreements are
    exactly [known]. *)
let check_fixed_run ~mark ~show ~marks ~known ~found judged =
  let without entries = List.filter (fun entry -> not (List.mem entry entries)) in
  let now = String.of_seq (Seq.map (fun (_, v) -> mark v) (List.to_seq judged)) in
  let changed =
    if now = marks then []
    else
      Printf.sprintf "[marks] is now %S:" now
      :: List.concat (List.mapi (fun i (source, _) ->
          let was = if i < String.length marks then marks.[i] else ' ' in
          if was = now.[i] then []
          else [Printf.sprintf "  '%c' became '%c': %s" was now.[i] source]) judged) in
  let problems =
    list_entries ~show "Disagreements that [known] lacks" (without known found)
    @ list_entries ~show "Entries of [known] that no longer hold" (without found known)
    @ changed in
  if problems <> [] then assert_failure (String.concat "\n" problems)

let check_family ?(count = fixed_count) judge family =
  let judged = judge_all (judge family) (programs ~seed:fixed_seed ~count family) in
  check_fixed_run ~mark ~show:show_verdict ~marks:family.marks
    ~known:(known_entries family) ~found:(disagreements judged) judged

(* {!check_family} fills these programs, so here it is enough to compare the
   reports. *)
let check_family_splits family =
  let show source site = match report_of ~site source with
    | None -> "inference does not finish"
    | Some r -> show_report r in
  List.iter (fun source ->
      assert_equal ~msg:("a split in place of the hole of " ^ source) ~printer:Fun.id
        (show source Expression) (show source Split))
    (List.filter can_split (programs ~seed:fixed_seed ~count:fixed_count family))

let sweep_variable = "INVARGENT_HOLE_SWEEP"
let rows_variable = "INVARGENT_HOLE_SWEEP_DIR"

(* Turns on the second pass of the sweeps that have one. *)
let second_pass_variable = "INVARGENT_HOLE_SWEEP_AGAIN"
let second_pass () = not (List.mem (Sys.getenv_opt second_pass_variable) [None; Some ""])

let suite_name = "HoleFill"

type sweep = {
  title : string;
  swept : family list;
  judge : family -> string -> (string * verdict) option;
  keep : string -> bool;  (** Whether to judge this program. *)
  site : site;  (** What the judge puts at the hole of a drawn program. *)
  again : (limit:int -> family -> string -> second) option;
  (** The second pass, as {!judge_again}. A split reports what its hole reports, the arms have
      fillings of their own, and {!costly_families} would take too long, so those
      sweeps have none. *)
}

let sweeps = [
  { title = "#1100: wide sweep"; swept = families;
    judge = judge_filled Expression; keep = (fun _ -> true); site = Expression;
    again = Some (fun ~limit { callers; _ } source -> judge_again ~limit ~callers source) };
  { title = "#1100: wide sweep"; swept = costly_families;
    judge = judge_filled Expression; keep = (fun _ -> true); site = Expression; again = None };
  { title = "#1436: wide sweep of what the callers must meet"; swept = caller_families;
    judge = judge_filled_callers; keep = (fun _ -> true); site = Expression;
    again = Some (fun ~limit { callers; _ } source -> judge_again ~limit ~callers source) };
  { title = "#1528: wide sweep beside another hole"; swept = beside_families;
    judge = judge_filled_beside; keep = (fun _ -> true); site = Expression;
    again = None };
  { title = "#1171: wide sweep of splits"; swept = families @ costly_families @ caller_families;
    judge = judge_filled Split; keep = can_split; site = Split; again = None };
  { title = "#1207: wide sweep of arms"; swept = arm_families;
    judge = judge_filled_arms; keep = (fun _ -> true); site = Expression; again = None };
  { title = "#1206: wide sweep of refused splits"; swept = refused_families;
    judge = judge_refused; keep = (fun _ -> true); site = Expression; again = None };
]

let sweep_case { title; _ } family = String.concat ":" [suite_name; title; family.name]

(** What a family leaves in the sweep's log once it has judged every program. *)
type finished = {
  case : string;
  drawn : int;
  judged : int;
  again : int;  (** The reports on which the second pass tried a filling. *)
  undecided : int;  (** The programs on which it reached its limit. *)
  raised : int;
  unlisted : int;  (** Disagreements that no list names, with the [raised]. *)
}

(** The sweep that the environment variable [variable] turns on. *)
type sweep_run = {
  label : string;
  variable : string;
  mutable log : string option;
  (** OUnit runs the families in worker processes, which inherit this path. *)
}

let hole_sweep = { label = "Hole sweep"; variable = sweep_variable; log = None }

(** Call this before OUnit starts its workers. *)
let start_sweep run = match Sys.getenv_opt run.variable with
  | None | Some "" -> ()
  | Some _ -> run.log <- Some (Filename.temp_file "sweep" ".log")

let log_finished run finished = match run.log with
  | None -> ()
  | Some path ->
    let ch = open_out_gen [Open_append; Open_binary] 0o600 path in
    Fun.protect ~finally:(fun () -> close_out ch) (fun () ->
        Marshal.to_channel ch (finished : finished) [])

let read_finished path =
  let ch = open_in_bin path in
  let rec read all = match (Marshal.from_channel ch : finished) with
    | finished -> read (finished :: all)
    | exception End_of_file -> all in
  Fun.protect ~finally:(fun () -> close_in ch) (fun () -> read [])

(** The exit status of a sweep that finished and found disagreements that no
    list names. [Tests] exits 1 when a case fails for another reason, and 2
    when its options are wrong. *)
let status_disagreements = 3

(** The line that ends a sweep, and the exit status, or [None] when none of the
    sweep's [cases] is among the [results] of the selected cases. A family
    outside [finished] stopped early, whatever stopped it. So did one that OUnit
    stopped before it could list its disagreements. *)
let conclude ~sweep ~cases ~finished results =
  let ran = List.filter (fun (case, _) -> List.mem case cases) results in
  let finished = List.filter (fun f -> match List.assoc_opt f.case ran with
      | Some OUnitTest.(RSuccess | RFailure _) -> true
      | _ -> false) finished in
  let is_finished (case, _) = List.exists (fun f -> f.case = case) finished in
  let missing = List.filter (fun result -> not (is_finished result)) ran in
  let total field = List.fold_left (fun sum f -> sum + field f) 0 finished in
  let counts = sp "%d programs drawn, %d judged, %d judged again, %d undecided at the time limit, \
                   %d stopped the judge, %d disagreements outside the lists"
      (total (fun f -> f.drawn)) (total (fun f -> f.judged)) (total (fun f -> f.again))
      (total (fun f -> f.undecided)) (total (fun f -> f.raised)) (total (fun f -> f.unlisted)) in
  if ran = [] then None
  else if missing <> [] then
    Some (sp "%s is INCOMPLETE: %d of %d families finished (%s). Not finished: %s"
            sweep (List.length ran - List.length missing) (List.length ran) counts
            (String.concat "; " (List.map fst missing)), 1)
  else
    let failed = List.filter (function
        | _, OUnitTest.(RSuccess | RSkip _) -> false
        | _ -> true) results in
    let explained (case, _) =
      List.exists (fun f -> f.case = case && f.unlisted > 0) finished in
    Some (sp "%s is complete: all %d families finished (%s)"
            sweep (List.length ran) counts,
          if failed = [] then 0
          else if List.for_all explained failed then status_disagreements
          else 1)

let hole_cases =
  List.concat_map (fun sweep -> List.map (sweep_case sweep) sweep.swept) sweeps

(** Ends the sweep that {!start_sweep} began, which consists of [cases]. Prints
    its last line and returns the exit status. Without a sweep, it leaves the
    [results] unread, which take a lookup for every case of the suite. *)
let end_sweep run ~cases results = match run.log with
  | None -> None
  | Some path ->
    let finished = read_finished path in
    Sys.remove path;
    let sweep = run.label ^ " " ^ Sys.getenv run.variable in
    Option.map (fun (line, status) -> Printf.printf "%s\n%!" line; status)
      (conclude ~sweep ~cases ~finished (Lazy.force results))

(** Writes one JSON object per program to a new file of the directory that the
    environment variable [variable] names, for a comparison of two builds. The
    file is named after [case]. The directory must exist. Anything already at
    the file's path, a link or a device included, fails the case, and nothing is
    overwritten. *)
let write_rows ~variable ~case ~row judged = match Sys.getenv_opt variable with
  | None | Some "" -> ()
  | Some dir ->
    let name = String.map (function
        | 'a'..'z' | 'A'..'Z' | '0'..'9' as c -> c
        | _ -> '_') case in
    let ch = open_out_gen [Open_wronly; Open_creat; Open_excl; Open_binary] 0o644
        (Filename.concat dir (name ^ ".jsonl")) in
    Fun.protect ~finally:(fun () -> close_out ch) (fun () ->
        List.iter (fun entry -> Printf.fprintf ch "%s\n" (Holes.json_object (row entry)))
          judged)

(** What the second pass did with a program. *)
type pass =
  | Not_judged
  | Judged
  | Cut_short  (** It reached its limit before the last filling. *)

(** [tools/compare_hole_sweeps.py] reads these fields and refuses others. The
    program is the one that the judge infers, with its [site] opened. *)
let sweep_row site ((source, verdict), pass) = [
  "program", Holes.json_string (open_site site source);
  "mark", Holes.json_string (String.make 1 (mark verdict));
  "verdict", Option.fold ~none:"null" ~some:(fun v -> Holes.json_string (show_verdict v)) verdict;
  "again", string_of_bool (pass = Judged);
  "undecided", string_of_bool (pass = Cut_short);
  "wrong", Holes.json_list (List.map Holes.json_string
                               (Option.fold ~none:[] ~some:wrong_items verdict));
]

(* The verdict after the second pass, if there is one, and what that pass did. It
   leaves out the reports that the first pass refutes and
   those for which it has no filling. One that it did not finish does not keep the
   verdict of the first pass. *)
let judge_twice again family (source, verdict as first) =
  let cut = ref false in
  match again, verdict with
  | Some again, Some (Agrees | Incomplete | Unsettled) ->
    (match judge_each ~raised:(fun msg -> Raised msg) (fun source ->
         match again family source with
         | No_filling -> None
         | Refuting [] -> verdict
         | Out_of_time [] -> cut := true; Some Undecided
         | Refuting labels -> Some (Excludes (String.concat " " labels))
         | Out_of_time labels -> cut := true; Some (Excludes (String.concat " " labels)))
         [source] with
     | [_, None] -> first, Not_judged
     | [_, Some (Raised _) as stopped] -> stopped, Not_judged
     | judged -> List.hd judged, if !cut then Cut_short else Judged)
  | _ -> first, Not_judged

let sweep_family sweep family =
  match Sys.getenv_opt sweep_variable with
  | None | Some "" ->
    skip_if true ("a wide sweep; set " ^ sweep_variable ^ "=SEED/COUNT to run it")
  | Some spec ->
    let seed, count =
      match Scanf.sscanf spec "%d/%d%!" (fun seed count -> seed, count) with
      | seed, count when count > 0 -> seed, count
      | _ | exception (Scanf.Scan_failure _ | Failure _ | End_of_file) ->
        assert_failure (sweep_variable ^ " takes SEED/COUNT with a positive COUNT, not " ^ spec) in
    let drawn = programs ~seed ~count family in
    let first = judge_all (sweep.judge family) (List.filter sweep.keep drawn) in
    let until = Sys.time () +. float_of_int again_family_seconds in
    let again = if not (second_pass ()) then None else
        Option.map (fun again family source ->
            again ~limit:(min again_seconds (seconds_until until)) family source) sweep.again in
    let rows = List.map (judge_twice again family) first in
    write_rows ~variable:rows_variable ~case:(sweep_case sweep family)
      ~row:(sweep_row sweep.site) rows;
    let judged = List.map fst rows
    and passes pass = List.length (List.filter (fun (_, did) -> did = pass) rows) in
    let again = passes Judged and undecided = passes Cut_short in
    let found = List.filter (fun entry -> not (List.mem entry (known_entries family @ known_beside)))
        (disagreements judged) in
    let count kind = List.length (List.filter (fun (_, verdict) -> kind verdict) judged) in
    let raised = count (function Some (Raised _) -> true | _ -> false) in
    let with_verdict = count Option.is_some - raised in
    Printf.printf "%s: %d programs judged, %d of them again: %d agree, %d incomplete, %d refused, %d unsettled, \
                   %d undecided at the time limit, %d with a lost requirement, %d with an excluded filling, \
                   %d refused needlessly; %d stopped the judge\n%!"
      (sweep_case sweep family) with_verdict again
      (count ((=) (Some Agrees))) (count ((=) (Some Incomplete)))
      (count ((=) (Some Refused)))
      (count ((=) (Some Unsettled))) undecided
      (count (function Some (Admits _ | Admits_and_excludes _) -> true | _ -> false))
      (count (function Some (Excludes _ | Admits_and_excludes _) -> true | _ -> false))
      (count ((=) (Some Refuses_needlessly))) raised;
    log_finished hole_sweep
      { case = sweep_case sweep family; drawn = List.length drawn;
        judged = with_verdict; again; undecided; raised; unlisted = List.length found };
    if found <> [] then
      assert_failure (String.concat "\n" (list_entries ~show:show_verdict
        (Printf.sprintf "%d disagreements that no list has"
           (List.length found))
        (List.sort (fun (a, _) (b, _) ->
             compare (String.length a, a) (String.length b, b)) found)))

(* The first program has two holes, so there is no one report to judge. *)
let check_raised () =
  let sources = [{|let f = fun u -> (?, ?)|}; {|let f = fun u -> let _ = positive ? in 0|}] in
  match judge_all judge sources with
  | [_, Some (Raised msg); _, Some Agrees] ->
    assert_equal ~printer:Fun.id ("2 reports for " ^ List.hd sources) msg
  | judged -> assert_failure (String.concat "\n" (List.map (fun (source, verdict) ->
      source ^ ": " ^ Option.fold ~none:"none" ~some:show_verdict verdict) judged))

let check_judged_twice () =
  let source = "a program" in
  let show ((_, verdict), again) =
    sp "%s, %s" (Option.fold ~none:"none" ~some:show_verdict verdict) (match again with
        | Not_judged -> "not judged again" | Judged -> "judged again" | Cut_short -> "cut short") in
  List.iter (fun (what, first, again, verdict, judged) ->
      assert_equal ~msg:what ~printer:show ((source, Some verdict), judged)
        (judge_twice (Option.map (fun result _ _ -> result ()) again) (List.hd families)
           (source, Some first))) [
    "no second pass", Agrees, None, Agrees, Not_judged;
    "a report that the first pass refutes", Excludes "0", Some (fun () -> Refuting ["u(0)"]),
    Excludes "0", Not_judged;
    "no further filling", Agrees, Some (fun () -> No_filling), Agrees, Not_judged;
    "no filling that refutes the report", Unsettled, Some (fun () -> Refuting []), Unsettled, Judged;
    "a filling that refutes the report", Incomplete, Some (fun () -> Refuting ["u(0)"; "u(True)"]),
    Excludes "u(0) u(True)", Judged;
    "a pass that reaches its limit", Agrees, Some (fun () -> Out_of_time []), Undecided, Cut_short;
    "a pass that reaches its limit after a refutation", Agrees, Some (fun () -> Out_of_time ["u(0)"]),
    Excludes "u(0)", Cut_short;
    "a filling that stops the judge", Agrees, Some (fun () -> raise Not_found),
    Raised "Not_found", Not_judged;
  ];
  (* The one variable in scope has the type [Pack]. *)
  let source = {|let f = fun b -> let h = ? in match b with Packed u -> let _ = h in True|} in
  assert_equal ~msg:source ~printer:show_second No_filling (judge_again source)

let check_rows () =
  let source = {|let f = fun u -> "\?"|} in
  List.iter (fun (verdict, pass, mark, shown, wrong) ->
      assert_equal ~printer:Fun.id
        (sp {|{"program": "let f = fun u -> \"\\?\"", "mark": "%s", "verdict": %s, "again": %b, "undecided": %b, "wrong": [%s]}|}
           mark shown (pass = Judged) (pass = Cut_short) wrong)
        (Holes.json_object (sweep_row Expression ((source, verdict), pass)))) [
    None, Not_judged, "-", "null", "";
    Some Agrees, Not_judged, "=", {|"Agrees"|}, "";
    Some Incomplete, Not_judged, "i", {|"Incomplete"|}, "";
    Some Unsettled, Not_judged, "?", {|"Unsettled"|}, "";
    Some Undecided, Cut_short, "u", {|"Undecided"|}, "";
    Some Agrees, Judged, "=", {|"Agrees"|}, "";
    Some (Excludes "0"), Judged, "!", {|"Excludes \"0\""|}, {|"excludes 0"|};
    Some (Excludes "0"), Cut_short, "!", {|"Excludes \"0\""|}, {|"excludes 0"|};
    Some Refused, Not_judged, "r", {|"Refused"|}, "";
    Some (Admits "4 u+1"), Not_judged, "!", {|"Admits \"4 u+1\""|}, {|"admits 4", "admits u+1"|};
    Some (Excludes "0"), Not_judged, "!", {|"Excludes \"0\""|}, {|"excludes 0"|};
    Some (Admits "4 (k, k) max(u,0) (u, k)"), Not_judged, "!", {|"Admits \"4 (k, k) max(u,0) (u, k)\""|},
    {|"admits 4", "admits (k, k)", "admits max(u,0)", "admits (u, k)"|};
    Some (Admits_and_excludes ("4", "0")), Not_judged, "!", {|"Admits_and_excludes (\"4\", \"0\")"|},
    {|"admits 4", "excludes 0"|};
    Some Refuses_needlessly, Not_judged, "!", {|"Refuses_needlessly"|}, {|"refuses needlessly"|};
    Some (Raised "Not_found"), Not_judged, "!", {x|"Raised {|Not_found|}"|x}, {|"raised Not_found"|};
  ];
  assert_equal ~printer:(String.concat "\n")
    [{|"let f = fun u -> positive ?"|}; {|"let f = fun u -> positive ?"|};
     {|"let f = fun u -> positive ?"|}; {|"let f = fun u -> positive ?"|};
     {|"let f = fun u -> positive (match True with ?)"|};
     {|"let f = fun u -> positive ?"|}; {|"let f = fun u -> positive ?"|}]
    (List.map (fun { site; _ } ->
         List.assoc "program" (sweep_row site (({|let f = fun u -> positive ?|}, Some Agrees), Judged)))
        sweeps)

let check_conclusion () =
  let finished case unlisted = { case; drawn = 9; judged = 7; again = 4; undecided = 2; raised = 1; unlisted } in
  let failure = OUnitTest.RFailure ("", None, None) in
  let ends (what, finished, results, expected) =
    assert_equal ~msg:what
      ~printer:(Option.fold ~none:"no sweep" ~some:(fun (line, status) ->
          sp "%s -- %d" line status))
      (Option.map (fun (line, status) -> "Hole sweep 7/9 is " ^ line, status) expected)
      (conclude ~sweep:"Hole sweep 7/9" ~cases:["a"; "b"] ~finished results) in
  let full unlisted =
    sp "complete: all 2 families finished (18 programs drawn, 14 judged, 8 judged again, \
        4 undecided at the time limit, 2 stopped the judge, %d disagreements outside the lists)" unlisted in
  let short =
    "INCOMPLETE: 1 of 2 families finished (9 programs drawn, 7 judged, 4 judged again, \
     2 undecided at the time limit, 1 stopped the judge, 3 disagreements outside the lists). Not finished: b" in
  let open OUnitTest in
  List.iter ends ([
      "nothing to report", [finished "a" 0; finished "b" 0],
      ["a", RSuccess; "b", RSuccess; "c", RSkip ""], Some (full 0, 0);
      "a disagreement", [finished "a" 3; finished "b" 0],
      ["a", failure; "b", RSuccess], Some (full 3, 3);
      "another case that failed", [finished "a" 3; finished "b" 0],
      ["a", failure; "b", RSuccess; "c", failure], Some (full 3, 1);
      "no family of the sweep", [], ["c", failure], None;
    ] @ List.map (fun (what, logged, result) ->
      what, finished "a" 3 :: logged, ["a", failure; "b", result], Some (short, 1)) [
      "a family that raised an exception", [], failure;
      "a family that OUnit skipped", [], RSkip "";
      "a family out of time before its list", [finished "b" 2], RTimeout Short;
      "a worker that died before the list", [finished "b" 2], RError ("", None);
    ])

let check_named cause (source, report, verdict) =
  match judge ~callers:(List.mem cause [callers_choose; opened_around]) source with
  | None -> assert_failure ("inference does not finish " ^ source)
  | Some found ->
    assert_equal ~msg:(cause ^ "\n" ^ source)
      ~printer:(fun (report, verdict) -> report ^ " -- " ^ show_verdict verdict)
      (report, verdict) found

let check_beside () =
  let judged ?claim source =
    match judge_beside ?claim (package_functions ^ source) with
    | Some found -> found
    | None -> assert_failure ("inference does not finish " ^ source) in
  let show (report, verdict) = report ^ " -- " ^ show_verdict verdict in
  List.iter (fun (cause, entries) -> List.iter (fun (source, report, verdict) ->
      assert_equal ~msg:(cause ^ "\n" ^ source) ~printer:show (report, verdict) (judged source))
      entries) named_beside;
  List.iter (fun (source, claim, verdict) ->
      assert_equal ~msg:source ~printer:show_verdict verdict (snd (judged ~claim source)))
    claims_beside

(* One character for each program: [=] for a report, [r] for a refusal and [-]
   where inference does not finish. *)
let shown_beside_an_input = "rrrr==-==rrrr===r==rr-=rrrr====rrr-==r==-r-==rrr=--==rr=rrrr"

let check_beside_an_input () =
  let family = { name = "a demand beside an input"; numeric_guard = true; open_fillings = [];
                 callers = false; generate = beside_an_input; marks = ""; known = [] } in
  let found = ref [] in
  let shown = List.map (fun source ->
      match report_of source with
      | None -> '-'
      | Some r when r.Holes.status <> Holes.Goal -> 'r'
      | Some r ->
        let body, _ = last_definition source and report = show_report r in
        List.iter (fun (name, _, _ as f) ->
            match left_out_with ~body source r (constant f) with
            | [] -> ()
            | values -> found := sp "%s\n%s\nfilled with %s, where u is %s" source report name
                  (String.concat ", " (List.map string_of_int values)) :: !found) fillings;
        '=') (programs ~seed:0 ~count:60 family) in
  assert_equal ~printer:(String.concat "\n") [] !found;
  assert_equal ~printer:Fun.id shown_beside_an_input (String.of_seq (List.to_seq shown))

(* Wrong reports that inference gave before #1151 and #1211, and the fillings
   that refute them. Each has one variable [u] in scope, and gives the index of
   [u], the index of the goal and what the report requires. *)
let refuted_claims =
  let index ?(factor = 1) name = NumDefs.Lin (factor, 1, Defs.VNam (Defs.Int_sort, name)) in
  let n = index "n" and k = index "k" and const c = NumDefs.Cst (c, 1) in
  let at_most a b = NumDefs.Leq (a, b, Defs.dummy_loc) in [
    {|let f = fun u -> (fun x -> match u with y when x <= u -> assert false | _ -> let _ = positive x in below x 3) ?|},
    n, const 3, [], Excludes "0 u+1 -u";
    (* The fillings give definitions that do not take 2, the input of the report. *)
    {|let f = fun u -> (fun x -> let _ = (match u with y when x <= u -> assert false | _ -> below x 3) in 0) ?|},
    const 2, const 3, [], Excludes "-1 0 -u 4-u";
    {|let f = fun u -> (fun x -> assert num u <= x; assert num 2 * x <= 3; True) ?|},
    n, n, [at_most (index ~factor:2 "n") (const 3)], Excludes "-1 0 u+1 -u";
    {|let f : ∀n[n ≤ 3]. Integer n → Bool = fun u -> let h = ? in let m = function y when u <= -1 -> below u h | _ -> True in let _ = assert num h <= 3; True in True|},
    n, n, [], Excludes "-1 0";
    (* The report lost a bound that is the same at every input. *)
    {|let f = fun u -> (fun x -> assert num u <= x; below x 3) ?|},
    n, k, [at_most n k], Admits "4";
    (* The report did not say that an arm can become unreachable. Only a filling
       with an input shows it. *)
    {|let f = fun u -> (fun x -> match u with y when x <= u -> True | _ -> True) ?|},
    n, k, [], Admits "u+1";
    {|let f : ∀n. Integer n → Bool = fun u -> (fun x -> match u with y when x <= u -> True | _ -> True) ?|},
    n, k, [], Admits "u+1";
  ]

(* Wrong reports that only the second pass refutes, each with one filling that
   does. The first three claim too narrow a type for a parameter, as the reports
   before #1254 did. The next two are the reports before #1267. *)
let claims_refuted_again =
  let integer t = Terms.(TCons (CNam "Integer", [num t])) in
  let index name = NumDefs.Lin (1, 1, Defs.VNam (Defs.Int_sort, name)) in
  let const c = NumDefs.Cst (c, 1) and any = Terms.TVar (Defs.VNam (Defs.Type_sort, "a")) in
  let at_most a b = Terms.A (Num_atom (NumDefs.Leq (a, b, Defs.dummy_loc))) in [
    {|let f = fun u v -> (fun x -> let _ = below u 3 in let _ = v + 1 in below x 3) ?|},
    ["u", integer (index "n"); "v", integer (index "n")], integer (index "k"),
    [at_most (index "k") (const 3)], "u+negv+4";
    {|let f = fun u -> (fun x -> True) ?|},
    ["u", integer (const 0)], any, [], "let_=positive(u+-1)inTrue";
    {|let f = fun u -> (fun x -> True) ?|},
    ["u", integer (index "n")], any, [], "let_=(matchuwithTrue->0|False->0)inTrue";
    {|let rec g = fun u -> let _ = Two (g (fun z -> z), 0) in ?|},
    ["u", any], integer (const 0), [], "u(0)";
    {|let rec g = fun u -> let _ = positive (g (u, 0)) in ?|},
    ["u", any], integer (index "n"), [at_most (const 0) (index "n")], "second(u)";
    (* The reports before #1317. *)
    {|let f = fun u -> let rec g = fun k -> ? in let _ = g (fun z -> z) + 1 in 0|},
    ["k", any], integer (index "n"), [], "k(0)";
    {|let f = fun u -> let rec g = fun k -> ? in let rec a = fun x -> g (x, 0) in let _ = a True + 1 in 0|},
    ["k", any], integer (index "n"), [], "second(k)";
    (* The report before #1490. The callers can pass 0 to 3. *)
    {|let f = fun u w -> (fun x -> (match w with TBool -> (match u with y when u <= 9 -> below u 3 | _ -> True) | TInt -> (match u with y when u <= 9 -> positive u | _ -> True))) ?|},
    ["u", integer (const 0); "w", Terms.(TCons (CNam "Tag", [TVar (Defs.VNam (Defs.Type_sort, "b"))]))],
    any, [], "let_=positive(u+-1)in0";
  ]

(* Reports before #1267 on a hole in a function inside the result. The type of
   the filled definition says there that the callers choose the type of [k]. *)
let claims_inside_a_result =
  let zero = Terms.(TCons (CNam "Integer", [num (NumDefs.Cst (0, 1))])) in
  List.map (fun result ->
      sp "let rec g = fun u -> let (m, _) = g True in let _ = Two (m 0, 0) in %s" result,
      ["k", Terms.TVar (Defs.VNam (Defs.Type_sort, "a"))], zero)
    ["((fun k -> ?), True)"; "let rec h = fun k -> ? in (h, True)";
     "let rec h = fun k -> ? in let n = h in (n, True)"]

(* The goal [Integer n] and two requirements that a report can have with it. *)
let integer_goal, at_least_0, at_most_3 =
  let n = NumDefs.Lin (1, 1, Defs.VNam (Defs.Int_sort, "n")) in
  let at_most a b = Terms.A (Num_atom (NumDefs.Leq (a, b, Defs.dummy_loc))) in
  Terms.(TCons (CNam "Integer", [num n])), at_most (NumDefs.Cst (0, 1)) n, at_most n (NumDefs.Cst (3, 1))

(* Reports before #1317 on a hole in a local function, with the fillings of the
   first pass that contradict each one (#1335). *)
let claims_in_a_local_function =
  let any name = name, Terms.TVar (Defs.VNam (Defs.Type_sort, name)) in [
    {|let f = fun u -> let rec g = fun k -> ? in let _ = g 0 + 1 in 0|}, [any "k"], [], "k";
    {|let f = fun u -> let rec g = fun k -> ? in let _ = g 0 + 1 in let _ = g True in 0|},
    [any "k"], [], "k";
    (* [g 0] is not negative, whatever [g] gives for other numbers. *)
    {|let f = fun u -> let rec g = fun k -> ? in let _ = positive (g 0) in 0|},
    [any "k"], [at_least_0], "k k+1 -k 4-k";
    {|let f = fun u -> let rec g = fun a -> let rec h = fun b -> ? in h in g 1 2 + 1|},
    [any "a"; any "b"], [], "a b";
    (* The two parameters [k] have nothing to do with each other. *)
    {|let f = fun u -> let rec h = fun k -> (fun x -> let _ = neg x in x) ? in let rec c = fun k -> below (h k) 3 in let _ = h 5 in 0|},
    [any "k"], [at_most_3], "k k+1 k-1 -k 4-k";
    (* The inner [k] is no parameter that the hole can use. Nothing asks for an
       integer here, so all these fillings fit. *)
    {|let f = fun k -> let _ = k + 1 in let rec g = fun a -> (?, (fun k -> if k then 0 else 0)) in g True|},
    [any "a"; "k", Terms.(TCons (CNam "Integer", [num (NumDefs.Lin (1, 1, Defs.VNam (Defs.Int_sort, "m")))]))],
    [], "bool pair fun a";
  ]

let claimed ?(requires = []) parameters goal r =
  {r with Holes.status = Holes.Goal; goal = Some goal; requires; conditional = [];
          bindings = List.map (fun (name, ty) ->
              {Holes.name; scheme = [], [], ty; local = true}) parameters}

let check_claim_inside_a_result (source, parameters, goal) =
  match judge ~claim:(claimed parameters goal) source with
  | Some (_, Excludes names) when List.mem "k" (split_names names) -> ()
  | found -> assert_failure (sp "k does not refute the report on %s: %s" source
                               (Option.fold ~none:"no report" ~some:(fun (_, v) -> show_verdict v) found))

let check_claim_in_a_local_function (source, parameters, requires, labels) =
  assert_equal ~msg:source ~printer:(Option.fold ~none:"no report" ~some:show_verdict)
    (Some (Excludes labels))
    (Option.map snd (judge ~claim:(claimed ~requires parameters integer_goal) source))

(* Reports with this goal on a hole in a local function that no filling
   contradicts. *)
let kept_in_a_local_function = [
  {|let f = fun u -> let rec g = fun k -> ? in let _ = g True + 1 in 0|}, [];
  (* A plain [let] has one type for all its calls, so [k] is what the call passes. *)
  {|let f = fun u -> let g = fun k -> ? in let _ = g 0 + 1 in 0|}, [];
  (* With [k] in the hole, no call can pass 4. *)
  {|let f = fun u -> let rec g = fun k -> (fun x -> below x 3) ? in 0|}, [at_most_3];
  (* The calls do not choose the type of [k], which is that of [x]. *)
  "external let any : ∀a. () → a = \"fun () -> assert false\"\n"
  ^ {|let f = fun u -> let x = any () in let rec g = fun k -> let _ = Two (k, x) in ? in let _ = positive (g x) in 0|},
  [at_least_0];
] @ List.map (fun source -> source, []) withheld_right

let check_kept_in_a_local_function (source, requires) =
  let claim = claimed ~requires ["k", Terms.TVar (Defs.VNam (Defs.Type_sort, "k"))] integer_goal in
  assert_equal ~msg:source ~printer:(Option.fold ~none:"no report" ~some:show_verdict)
    (Some Agrees) (Option.map snd (judge ~claim source));
  assert_equal ~msg:source ~printer:show_second (Refuting []) (judge_again ~claim source)

let check_refuted_again (source, parameters, goal, requires, label) =
  let claim = claimed ~requires parameters goal in
  let printer = Option.fold ~none:"no report" ~some:show_verdict in
  assert_equal ~msg:source ~printer (Some Agrees) (Option.map snd (judge ~claim source));
  let found = judge_again ~claim source in
  assert_bool (sp "%s does not refute the report on %s: %s" label source (show_second found))
    (match found with Refuting labels -> List.mem label labels | _ -> false)

(* A report that inference really gives, which no filling refutes. *)
let check_kept_again () =
  List.iter (fun source ->
      assert_equal ~msg:source ~printer:show_second (Refuting []) (judge_again source)) [
    {|let f = fun u v -> (fun x -> let _ = below u 3 in let _ = v + 1 in below x 3) ?|};
    {|let f = fun u -> (fun x -> True) ?|};
    {|let rec g = fun u -> let _ = positive (g True) in ?|};
    (* The sum [u + 4] is 14 at an input that the condition covers. *)
    {|let f = fun u -> (fun x -> let _ = (match u with y when u <= 10 -> positive x | _ -> True) in 0) ?|}]

let check_fillings_in_time () =
  let filling label = {label; text = label; alternatives = []} in
  let clock = ref 0 in
  let refutes (f : filling) = match f.label with
    | "yes" -> true
    | "no" -> false
    | "slow" -> incr clock; false
    | _ -> raise Defs.Attempt_timeout in
  List.iter (fun (labels, expected) ->
      clock := 0;
      assert_equal ~msg:(String.concat " " labels) ~printer:show_second expected
        (try_fillings ~late:(fun () -> !clock > 0) refutes (List.map filling labels))) [
    ["no"; "yes"; "no"], Refuting ["yes"];
    ["no"; "timeout"], Out_of_time [];
    ["yes"; "timeout"], Out_of_time ["yes"];
    (* A filling after one that reached its own limit still counts. *)
    ["timeout"; "yes"], Out_of_time ["yes"];
    ["yes"; "slow"], Out_of_time ["yes"];
    ["slow"; "yes"], Out_of_time [];
  ];
  (* Inference reaches its limit on the last filling that the pass infers. *)
  let source, parameters, goal, requires, _ = List.hd claims_refuted_again
  and inferred = ref 0 in
  let judge_again ~infer = judge_again ~infer ~claim:(claimed ~requires parameters goal) in
  let infer_until last program =
    incr inferred;
    if !inferred = last then raise Defs.Attempt_timeout else infer_types program in
  let found = match judge_again ~infer:(infer_until 0) source with
    | Refuting (_ :: _ as found) -> found
    | second -> assert_failure (source ^ ": " ^ show_second second) in
  let last = !inferred in
  inferred := 0;
  match judge_again ~infer:(infer_until last) source with
  | Out_of_time before ->
    assert_bool "the pass keeps what it found before"
      (before = found || before = List.rev (List.tl (List.rev found)))
  | second -> assert_failure (source ^ ": " ^ show_second second)

let check_refuted_claim ?incomplete (source, u, index, requires, verdict) =
  let integer t = Terms.(TCons (CNam "Integer", [num t])) in
  let claim r = {r with Holes.status = Holes.Goal; goal = Some (integer index); incomplete;
                        requires = List.map (fun atom -> Terms.(A (Num_atom atom))) requires;
                        bindings = [{Holes.name = "u"; scheme = [], [], integer u; local = true}]} in
  match judge ~callers:(Aux.contains source "let f :") ~claim source with
  | None -> assert_failure ("inference does not finish " ^ source)
  | Some (_, found) ->
    assert_equal ~msg:source ~printer:show_verdict verdict found

(* The filling [four + neg c] computes with a value that the package picked, so a
   report must admit it at every such value. The judge of the family must see that
   the report without its condition does not (#1363). *)
let check_opened_value () =
  let { callers; _ } = List.hd costly_families in
  let claim r = Holes.{ r with conditional = []; requires =
      r.requires @ List.concat_map (fun c -> c.conclusion) r.conditional } in
  let source = package_functions
               ^ {|let f = fun u -> let c = root u in (fun x -> let (a, b) = span c in let _ = positive x in 0) ?|} in
  assert_equal ~printer:(Option.fold ~none:"no report" ~some:show_verdict)
    (Some (Excludes "4-c")) (Option.map snd (judge ~callers ~claim source))

(* The judge must see that a condition on a type asks too much. Inference accepts
   the fillings where [u] is 0 and [w] is a [Tag Bool] (#1384). *)
let check_condition_on_type () =
  let stricter r = {r with Holes.conditional = List.map (fun c ->
      {c with Holes.conclusion = List.map (function
           | Terms.A (Num_atom (NumDefs.Leq (Cst (0, 1), n, loc))) ->
             Terms.A (Num_atom (NumDefs.Leq (Cst (1, 1), n, loc)))
           | _ -> assert_failure "a conclusion other than 0 ≤ n") c.Holes.conclusion})
      r.Holes.conditional} in
  let source =
    {|let f = fun u w -> (fun x -> match w with TBool -> positive u | TInt -> True) ?|} in
  match judge ~claim:stricter source with
  | Some (report, Excludes names) ->
    assert_equal ~printer:Fun.id "any type, a = Bool ⟹ 1 ≤ n" report;
    assert_bool names (List.mem "0" (split_names names))
  | found -> assert_failure (Option.fold ~none:"no report"
                               ~some:(fun (_, v) -> show_verdict v) found)

(* A report that lost its condition on the callers admits every filling, as
   inference does, and only the values of [u] refute it (#1436). *)
let check_lost_condition () =
  let source =
    package_functions
    ^ {|let f = fun u w -> (fun x -> match w with TBool -> positive u | TInt -> True) ?|} in
  let lost r = {r with Holes.conditional = []} in
  let printer = Option.fold ~none:"no report" ~some:show_verdict in
  let verdict judged = Option.map snd judged in
  assert_equal ~msg:"the right report" ~printer (Some Agrees) (verdict (judge_callers source));
  assert_equal ~msg:"no filling alone" ~printer (Some Agrees) (verdict (judge ~claim:lost source));
  match verdict (judge_callers ~claim:lost source) with
  | Some (Admits names) when List.mem "u=-4" (split_names names) -> ()
  | found -> assert_failure (printer found)

(* Each condition allows some [n], and the two together allow none. The callers
   of the first definition can choose [Bool] for both variables. In the second
   one both follow from the types of the parameters. In the last one only one
   does, and the report is right. Where the types are open, each condition may
   have an [n] of its own. *)
let check_conditions_together () =
  let open Terms in
  let var name = TVar (Defs.VNam (Defs.Type_sort, name)) in
  let tag name = TCons (CNam "Tag", [var name]) in
  let n = NumDefs.Lin (1, 1, Defs.VNam (Defs.Int_sort, "n")) in
  let on name l r = {
    Holes.premise = [Eqty (var name, TCons (CNam "Bool", []), Defs.dummy_loc)];
    conclusion = [A (Num_atom (NumDefs.Leq (l, r, Defs.dummy_loc)))]} in
  let claim r = {
    (claimed ["v", tag "a"; "w", tag "b"] (var "c") r) with
    Holes.any_type = true; given = [];
    conditional = [on "a" (NumDefs.Cst (0, 1)) n; on "b" n (NumDefs.Cst (-1, 1))]} in
  let source = {|let f : ∀a, b. Tag a → Tag b → Integer 0 = fun v w -> (fun x -> 0) ?|} in
  let r = match report_of source with
    | Some r -> claim r | None -> assert_failure ("no report on " ^ source) in
  let zero = TCons (CNam "Integer", [num (NumDefs.Cst (0, 1))]) in
  assert_bool "open types" (fits r zero []);
  List.iter (fun (source, right) ->
      match judge ~claim source with
      | Some (_, Agrees) when right -> ()
      | Some (_, Excludes names) when not right && List.mem "0" (split_names names) -> ()
      | found -> assert_failure (source ^ ": " ^ Option.fold ~none:"no report"
                                   ~some:(fun (_, v) -> show_verdict v) found)) [
    source, false;
    {|let f : Tag Bool → Tag Bool → Integer 0 = fun v w -> (fun x -> 0) ?|}, false;
    {|let f : Tag Bool → Tag Int → Integer 0 = fun v w -> (fun x -> 0) ?|}, true]

(* A report that lost the requirement of the second arm, with and without the
   note that an arm can become unreachable. The note explains why inference
   refuses [u + 1], which kills the first arm, but not why it refuses [-1]. *)
let lost_beside_a_note =
  let index name = NumDefs.Lin (1, 1, Defs.VNam (Defs.Int_sort, name)) in
  let claim verdict =
    {|let f = fun u -> (fun x -> match u with y when x <= u -> True | _ -> positive x) ?|},
    index "n", index "k", [], Admits verdict in [
    None, claim "-1 u+1";
    Some decides_arm, claim "-1";
    (* The note about the inputs explains neither. *)
    Some leaves_out, claim "-1 u+1";
  ]

(* [4] kills the guarded arm in both programs, and the report has lost the bound
   of the assertion. In the first, [4] meets what the arm asks, so only the lost
   bound explains the refusal. In the second, the arm explains it too. *)
let lost_beside_a_dead_arm = [
    {|let f = fun u -> (fun x -> let m = function y when x <= 1 -> positive x | _ -> True in assert num x <= 3; True) ?|},
    Admits "4";
    {|let f = fun u -> (fun x -> let m = function y when x <= 1 -> positive (neg x) | _ -> True in assert num x <= 3; True) ?|},
    Incomplete;
  ]

let check_lost_beside_a_dead_arm (source, verdict) =
  let claim r =
    assert_bool ("no bound to lose in " ^ source) (r.Holes.requires <> []);
    assert_equal ~msg:source ~printer:(Option.value ~default:"no note")
      (Some decides_arm) r.incomplete;
    {r with requires = []} in
  assert_equal ~msg:source ~printer:(Option.fold ~none:"no report" ~some:show_verdict)
    (Some verdict) (Option.map snd (judge ~claim source))

let show_outcome = function
  | Accepted -> "Accepted" | Mismatch -> "Mismatch"
  | Out_of_range -> "Out_of_range" | Gave_up -> "Gave_up"

(* Inference refuses the first filling and accepts the second. [outcome] says
   how it refuses, where that matters. *)
let check_told_apart ?outcome (source, refused, fits) =
  assert_equal ~msg:(fits ^ " in " ^ source) ~printer:show_outcome Accepted (fill source fits);
  (* [Gave_up] would not show that inference refuses the filling. *)
  let found = fill source refused in
  let expected = match outcome, found with
    | Some outcome, _ -> outcome
    | None, Mismatch -> Mismatch
    | None, _ -> Out_of_range in
  assert_equal ~msg:(refused ^ " in " ^ source) ~printer:show_outcome expected found

let check_scope (_, source, open_fillings, fits) =
  let report = match report_of source with
    | None -> assert_failure ("inference does not finish " ^ source)
    | Some r -> show_report r in
  let expected = if fits then Accepted else Mismatch in
  assert_equal ~msg:source ~printer:(String.concat "\n")
    ((if fits then "any type"
      else "unavailable: hole requirement depends on a later use of its result")
     :: List.map (fun filling -> filling ^ " " ^ show_outcome expected) open_fillings
     @ List.map (fun filling -> filling ^ " Accepted") ["True"; "0"])
    (report :: List.map (fun filling -> filling ^ " " ^ show_outcome (fill source filling))
       (open_fillings @ ["True"; "0"]))

(* Inference reaches a search limit on [-1] in half of these programs, so
   {!judge} would let the report admit it. *)
let check_joint source =
  match report_of source with
  | None -> assert_failure ("inference does not finish " ^ source)
  | Some r ->
    assert_equal ~msg:source ~printer:(String.concat " ") ["0"; "4"]
      (List.filter_map (fun (name, _, ty) ->
           if List.mem name integers && admits r ty then Some name else None) fillings)

(* {!GuardFillTest} takes a failure without an answer for no verdict. *)
let failures = Terms.[
  Contradiction (Defs.Type_sort, "Type mismatch", None, Defs.dummy_loc), Mismatch;
  Contradiction (Defs.Type_sort, "Should not be existential", None, Defs.dummy_loc), Mismatch;
  NoAnswer (Defs.Num_sort, Invargent_search.NumSort.abduction_failed_msg, None, Defs.dummy_loc),
  Out_of_range;
  NoAnswer (Defs.Type_sort, Invargent_search.Problem.reachable_assert_msg, None, Defs.dummy_loc),
  Out_of_range;
  NoAnswer (Defs.Num_sort, "Could not witness satisfiability of numeric precondition", None,
            Defs.dummy_loc), Gave_up;
  NoAnswer (Defs.Type_sort, "term abduction failed", None, Defs.dummy_loc), Gave_up;
  Defs.Attempt_timeout, Gave_up;
]

let check_failures () =
  Defs.clear_solver_flags ();
  List.iter (fun (exn, outcome) ->
      assert_equal ~msg:(Printexc.to_string exn) ~printer:show_outcome
        outcome (outcome_of_failure exn)) failures;
  let unknown = Terms.NoAnswer (Defs.Num_sort, "a new message", None, Defs.dummy_loc) in
  assert_raises unknown (fun () -> outcome_of_failure unknown)

(* The greatest or least integer that each report admits (#1151, #1153), and the next
   one, which inference refuses. *)
let boundaries = [
  {|let f : ∀n. Integer n → Bool = fun u -> let p = ? in assert num p <= 3; True|}, 3, 4;
  {|let f = fun u -> let p = ? in assert num 3 * p <= 3; 0|}, 1, 2;
  {|let f = fun u -> let p = ? in assert num -2 * p <= 3; 0|}, -1, -2;
  {|let f = fun w -> let rec h = Cell ? in let _ = Two (h, Cell 2) in True|}, 2, 1;
  {|let f = fun w -> let rec h = Cell ? in let _ = Two (h, Cell 2) in True|}, 2, 3;
  {|let f = fun u -> (fun x -> match u with y when x <= 0 -> assert false | _ -> 1) ?|}, 1, 0;
  {|let rec g = fun k -> let rec h = fun x -> positive x in let _ = h (g True) in ?|}, 0, -1;
  {|let f = fun u -> let rec h = fun x -> assert num x <= 3; 0 in let rec p = ? in let _ = h p in 0|}, 3, 4;
  {|let f = fun u -> let rec h = ? in assert num h + 3 * h <= 3; 0|}, 0, 1;
  {|let f = fun u -> let rec h = ? in assert num h + 1 * h <= 3; 0|}, 1, 2;
  {|let f = fun u -> (fun x -> let m = fun y -> (match y with z when 3 <= x -> assert false | _ -> 1) in positive x) ?|}, 2, 3;
  {|let f = fun u -> let rec h = fun z -> positive z in (fun x -> let m = fun y -> h x in match (x, 1) with (a, b) -> let _ = neg a in b) ?|}, 0, -1;
]

(* Programs whose hole decides that an arm is reachable (#1151), with a filling
   that inference accepts and one that makes an arm unreachable. No integer does
   that to an arm of the first five: the filling has to depend on a variable in
   scope. *)
let deciding = [
  {|let f = fun u -> (fun x -> match u with y when x <= u -> True | _ -> True) ?|},
  "zero", "(u + 1)";
  {|let f : ∀n. Integer n → Bool = fun u -> (fun x -> match u with y when x <= u -> True | _ -> True) ?|},
  "zero", "(u + 1)";
  {|let f = fun u -> let rec g = fun z -> ? in let a = function y when g True <= u -> True | _ -> False in 0|},
  "zero", "(u + 1)";
  {|let f = fun u -> let rec g = fun z -> ? in let rec k = g in let a = function y when k True <= u -> True | _ -> False in 0|},
  "zero", "(u + 1)";
  (* [u] is at least 11 on the way to the inner guard, where nothing bounds the
     hole. *)
  {|let f = fun u v -> (fun x -> match u with y when u <= 10 -> (assert num x <= 3; 0) | y when 11 <= u -> (let m = function y when x <= 3 -> True | _ -> False in 0) | _ -> 0) ?|},
  "zero", "(u + -7)";
  (* The uses of [h] have one index, in the guards too. *)
  {|let f = fun u -> let rec h = ? in let a = function y when h <= y -> True | _ -> False in let b = function y when h <= 3 -> True | _ -> False in let c = function y when h <= y -> True | _ -> False in 0|},
  "zero", "four";
]

(* The arm runs only where [root x] has a value. The condition of the package
   opened before it hides nothing of that (#1337). *)
let deciding = deciding @ List.map (fun (source, keeps, kills) ->
    package_functions ^ source, keeps, kills) [
  {|let f = fun u -> (fun x -> let a = root u in let a = root x in let _ = (match u with y when u <= 3 -> 0 | _ -> 0) in 0) ?|},
  "zero", "minus";
  {|let f = fun u -> let (c, d) = span u in (fun x -> let _ = positive (neg x) in let a = root (c + 1) in let a = root x in let _ = (match u with y when u <= 3 -> 0 | _ -> 0) in 0) ?|},
  "zero", "minus";
]

let check_deciding (source, keeps, kills) =
  (match report_of source with
   | None -> assert_failure ("inference does not finish " ^ source)
   | Some r ->
     assert_equal ~msg:source Holes.Goal r.Holes.status;
     assert_equal ~msg:source ~printer:(Option.value ~default:"no note")
       (Some decides_arm) r.Holes.incomplete);
  assert_bool (sp "%s filled with %s" source keeps) (fill source keeps = Accepted);
  match infer (replace_hole source kills) with
  | exception Terms.(Contradiction (_, msg, _, _) | NoAnswer (_, msg, _, _)) ->
    assert_equal ~msg:source ~printer:Fun.id Terms.unreachable_arm_msg msg
  | () -> assert_failure (sp "inference accepts %s in %s" kills source)

(* Fillings that inference accepts, although each contradicts an index or a type
   that the hole's report would name (#1211, #1254). *)
let escapes =
  let issue =
    {|let f = fun u -> (fun x -> match u with y when x <= u -> assert false | _ -> let _ = positive x in below x 3) ?|}
  and signature =
    {|let f : ∀n[n ≤ 3]. Integer n → Bool = fun u -> let h = ? in let m = function y when u <= -1 -> below u h | _ -> True in let _ = assert num h <= 3; True in True|} in [
  "", issue, "zero";
  "", signature, "zero";
  "", signature, "minus";
  "", {|let f = fun u -> (fun x -> assert num u <= x; assert num 2 * x <= 3; True) ?|}, "(u + 1)";
  (* Each arm bounds the hole for its own inputs. *)
  "", {|let f = fun u -> (fun x -> match u with y when u <= 3 -> positive x | _ -> positive (neg x)) ?|},
  "(3 + neg u)";
  (* The patterns of [m] contradict each other and do not concern the hole. *)
  "", {|let f = fun u -> let m = fun s -> (match s with TBool -> 0 | TInt -> 0) in (fun x -> match u with y when x <= u -> assert false | _ -> let _ = positive x in below x 3) ?|},
  "zero";
  (* So do these, and they are connected to the hole through [s]. *)
  "", {|let f = fun s u -> let _ = (match s with TBool -> 0 | TInt -> 0) in (fun x -> match u with y when x <= u -> assert false | _ -> let _ = positive x in below x 3) ?|},
  "zero";
  (* The equation that [Zero] gives is about [m], which the signature binds, and
     [u] has the type [Integer k]. *)
  "", {|datatype Kind : type
datacons Zero : Kind (Integer 0)
let f : ∀c, m, k[c = Kind (Integer m) ∧ 0 ≤ k ∧ k ≤ m]. Integer k → c → Bool = fun u -> (fun x -> let _ = positive x in fun s -> match (s, 0) with (Zero, _) -> positive (neg x) | _ -> True) ?|},
  "u";
  {|external let grow : ∀n. Integer n → ∃k[k = max (n, 2 n)]. Integer k = "fun x -> max x (2 * x)"
|},
  {|let f : ∀n[-3 ≤ n]. Signed n → Integer n → Bool = fun s u -> let h = ? in let m = function y when u <= 2 -> below u h | _ -> True in let m = function y when u <= -1 -> below h u | _ -> True in True|},
  "grow u";
  (* The branches of [k] relate [u] to 0 before the hole (#1254). *)
  "", {|let f = fun u -> let k = efunction y -> (match y with True -> u | False -> 0) in (fun x -> let _ = Two (x, u) in True) ?|},
  "four";
  (* No premise separates these branches, so the hole has their equations in
     scope. *)
  "", {|let f = fun u -> let k = efunction y -> (match y with a -> u | b -> 0) in (fun x -> let _ = Two (x, u) in True) ?|},
  "four";
  (* The goal would be right, but the branches make [u] 0, and [u + 1] fits where
     [u] is -1. *)
  "", {|let f = fun u -> (fun x -> let k = efunction y -> (match y with True -> 0 | False -> u) in let _ = below x 3 in positive (neg x)) ?|},
  "(u + 1)";
  (* Here [u] can be a Boolean, or an integer from 1. *)
  "", {|let f = fun u -> (fun x -> let k = efunction y -> (match y with True -> 0 | False -> u) in let _ = Two (x, True) in True) ?|},
  "u";
  "", {|let f = fun u -> let _ = u + 1 in (fun x -> let k = efunction y -> (match y with True -> 0 | False -> u) in let _ = Two (x, True) in True) ?|},
  "(positive (u + -1))";
  "", {|let f = fun u -> let k = efunction y -> (match y with True -> 0 | False -> u) in let _ = ? in True|},
  "(positive (u + -1))";
  (* The type of [p] has a package beside the number that the branches make 0. *)
  "", {|external let upz : ∀n. Integer n → ∃k[k = max (n, 0)]. Integer k = "fun x -> max x 0"
let f = fun p -> (fun x -> let (u, h) = p in let _ = Two (h, upz) in let k = efunction y -> (match y with True -> 0 | False -> u) in let _ = Two (x, 1) in True) ?|},
  "(let (v, _) = p in v)";
  (* Only [z] has to be positive. *)
  "", {|let f = fun u z -> (fun x -> let _ = Two (x, u) in let k = efunction y -> (match y with True -> u | False -> z) in let _ = positive z in True) ?|},
  "minus";
  "", {|let f = fun u z -> (fun x -> let _ = x + 1 in let k = efunction y -> (match y with True -> x | False -> z) in let _ = positive z in True) ?|},
  "minus";
  (* The branches give [x] the index of [u], which nothing bounds. *)
  "", {|let f = fun u -> (fun x -> let k = efunction y -> (match y with True -> x | False -> u) in x + 1) ?|},
  "(u + 1)";
  "", {|let f = fun u -> (fun x -> let _ = x + 1 in let k = efunction y -> (match y with True -> x | False -> u) in True) ?|},
  "(u + 1)";
  (* No variable at the hole has the type of [w]. *)
  "", {|let f = fun u -> (fun x -> let _ = x + 1 in let g = fun w -> (let k = efunction y -> (match y with True -> x | False -> w) in positive w) in True) ?|},
  "minus";
  "", {|let f = fun u -> (fun x -> let g = fun w -> (let k = efunction y -> (match y with True -> x + 1 | False -> neg w) in positive w) in True) ?|},
  "four";
  (* The branches give the two parts of the pair one type. *)
  "", {|external let flip : ∀a, b. (a, b) → (b, a) = "fun (x, y) -> (y, x)"
let f = fun u -> (fun x -> let k = efunction y -> (match y with True -> x | False -> flip x) in True) ?|},
  "(1, True)";
] @ List.map (fun (source, filling) -> "", package_functions ^ source, filling) [
  (* The branches of [k] cannot have one type, so inference packs each one. The
     package gives [z] an index, or [u] two, for which nothing asks (#1318). *)
  {|let f = fun u z -> (fun x -> let k = efunction y -> (match y with True -> x + 1 | False -> (match u with True -> z | False -> x)) in positive x) ?|},
  "(let _ = (match z with True -> 0 | False -> 0) in 1)";
  {|let f = fun u -> (fun x -> let k = efunction y -> (match y with True -> u | False -> pk 0) in let (c, d) = u in let _ = Two (x, 1) in True) ?|},
  "(let (_, w) = u in if w then 1 else 1)";
  (* Any type fits the hole, and still not every type fits [z]. *)
  {|let f = fun u z -> let k = efunction y -> (match y with True -> 0 | False -> (match u with True -> z | False -> 1)) in ?|},
  "(match z with True -> 0 | False -> 0)";
  (* The graph does not follow a hole through the identity. *)
  {|let f = fun u z -> let k = efunction y -> (match y with True -> 0 | False -> (match u with True -> z | False -> 1)) in let h = ? in (fun a -> a) h|},
  "(match z with True -> 0 | False -> 0)";
  (* [root] returns nothing for a negative argument, so what follows its let then
     holds for no reason (#1318). *)
  {|let f = fun u -> (fun x -> let y = root x in let _ = Two (x, 4) in 0) ?|}, "minus";
  {|let f = fun u -> (fun x -> let y = root x in let _ = Two (x, 4) in positive x) ?|}, "minus";
  {|let f = fun u -> (fun x -> let g = fun v -> (let y = root v in let _ = Two (v, 4) in 0) in g x) ?|},
  "minus";
  {|let f = fun u -> (fun x -> let k = efunction y -> (let r = root x in let _ = Two (x, 4) in r) in 0) ?|},
  "minus";
  {|let f = fun u -> (fun x -> let (a, b) = span (neg x) in let _ = Two (x, 4) in 0) ?|}, "(neg four)";
  (* Nor does [u] have to be 0, or [v] to be 4, in any of these (#1337). *)
  {|let f = fun u -> (fun x -> let a = root u in let _ = Two (u, 0) in 0) ?|},
  "(let _ = positive (neg u + -1) in 0)";
  {|let f = fun u v -> (fun x -> let _ = v + 1 in let a = root u in let _ = Two (v, 4) in 0) ?|},
  "(let _ = positive (neg u + -1) in let _ = positive (neg v) in 0)";
]

(* A function in scope that returns a package changes no report. *)
(* The equation that [TZ] gives is about [b], which the signature binds, and [z]
   has the type [b]. That either type fits is found first (#1399). *)
let escape_to_equal_type =
  "", {|datacons TZ : Tag (Tag (Integer 0))
external let need_zero : Integer 0 → Bool = "fun _ -> true"
let f : ∀b, c[c = Tag b]. b → Tag c → Bool = fun z s -> (fun x -> match s with TZ -> need_zero x | _ -> True) ?|},
  "z"

let check_escape ?(reason = "an index or a type that inference picked") (declare, source, filling) =
  List.iter (fun source ->
      assert_equal ~msg:source ~printer:Fun.id
        ("unavailable: hole requirement depends on " ^ reason)
        (Option.fold ~none:"no report" ~some:show_report (report_of source)))
    [source; (if declare = "" then package else declare) ^ source];
  assert_equal ~msg:(filling ^ " in " ^ source) ~printer:show_outcome Accepted
    (fill ~declare source filling)

(* A let may open a package once some function in scope returns one. Each report
   has to be the same as without that function, and right for the package too. *)
let let_reports = [
  {|let f = fun u -> let h = ? in let m = fun y -> (let _ = positive h in 0) in 0|},
  "Integer n, 0 ≤ n", "(upz u)";
  {|let f = fun u -> let h = ? in let m = function y when u <= -1 -> below h 3 | _ -> positive h in True|},
  "Integer k, 0 ≤ k, n ≤ -1 ⟹ k ≤ 3", "(upz u)";
  (* Inference still picks the index [n] here, and [upz u] is no [Integer n]. *)
  {|let f : ∀n[n ≤ 3]. Integer n → Bool = fun u -> let h = ? in let m = function y when u <= -1 -> below u h | _ -> True in let _ = assert num h <= 3; True in True|},
  "unavailable: hole requirement depends on an index or a type that inference picked", "(upz u)";
]

let check_let_report (source, report, filling) =
  let shown source = Option.fold ~none:"no report" ~some:show_report (report_of source) in
  assert_equal ~msg:source ~printer:Fun.id report (shown source);
  assert_equal ~msg:("beside a package, " ^ source) ~printer:Fun.id report
    (shown (package ^ source));
  assert_equal ~msg:(filling ^ " in " ^ source) ~printer:show_outcome Accepted
    (fill ~declare:package source filling)

(* Reports that hold beside a package (#1318), each with a filling. *)
let package_reports = [
  (* The package always has a value. *)
  {|let f = fun u -> (fun x -> let (_, y) = pk x in let _ = Two (x, 4) in 0) ?|}, "Integer 4", "four";
  {|let f = fun u -> (fun x -> let (a, _) = pk x in let _ = Two (a, 0) in 0) ?|}, "Integer 0", "zero";
  {|let f = fun u -> (fun x -> let y = upz u in let _ = Two (x, 4) in 0) ?|}, "Integer 4", "four";
  (* It has one because the program asks for a positive [x], or for 4. *)
  {|let f = fun u -> (fun x -> let _ = positive x in let y = root x in let _ = Two (x, 4) in 0) ?|},
  "Integer 4", "four";
  {|let f = fun u -> (fun x -> let _ = Two (x, 4) in let y = root x in let z = root y in let _ = Two (x, 4) in 0) ?|},
  "Integer 4", "four";
  (* The same for bounds and for the type of [u] (#1337). *)
  {|let f = fun u -> (fun x -> let (a, b) = pk u in let _ = below 1 x in 0) ?|},
  "Integer k, 1 ≤ k", "four";
  {|let f = fun u -> (fun x -> let a = upz u in let _ = below 1 x in 0) ?|},
  "Integer k, 1 ≤ k", "four";
  {|let f = fun u -> (fun x -> let _ = positive u in let a = root u in let _ = below 1 x in 0) ?|},
  "Integer k, 1 ≤ k, 0 ≤ n", "four";
  {|let f = fun u -> (fun x -> let _ = positive u in let a = root u in let _ = Two (u, 0) in 0) ?|},
  "any type", "True";
  {|let f : ∀n[0 ≤ n]. Integer n → Bool = fun u -> (fun x -> let a = root u in let _ = below 1 x in True) ?|},
  "Integer k, 1 ≤ k", "four";
  (* Inference packs the branches of [k], which open packages that always have a
     value. *)
  {|let f = fun u v z -> (fun x -> let k = efunction y -> (match y with True -> pk z | False -> pk z) in let _ = z + 1 in let _ = Two (x, z) in positive z) ?|},
  "Integer n, 0 ≤ n", "z";
  (* The hole runs only where [a] has a value, and [u] is 0 there. *)
  {|let f = fun u -> let a = root u in let _ = Two (u, 0) in ?|}, "any type", "True";
  (* The hole can count on the value of [a], and [x] follows no let that opens
     a package in the other two. *)
  {|let f = fun u -> let a = root u in (fun x -> let _ = below 1 x in 0) ?|},
  "Integer k, 1 ≤ k", "four";
  {|let f = fun u -> (fun x -> let _ = (let a = root u in 0) in let _ = below 1 x in 0) ?|},
  "Integer k, 1 ≤ k", "four";
  {|let f = fun u -> (fun x -> let g = fun y -> below 1 x in let a = root u in g 0) ?|},
  "Integer k, 1 ≤ k", "four";
  (* The program itself fixes the types of [u], [c] and [d]. *)
  {|let f : ∀n. Integer n → Bool = fun u -> (fun x -> let k = efunction y -> u in let r = k True in let _ = below u r in let _ = Two (x, 0) in True) ?|},
  "Integer 0", "zero";
  {|let f = fun u v -> let (c, d) = u in let _ = c + 1 in let _ = d + 1 in (fun x -> let k = efunction y -> (match y with True -> (0, 0) | False -> (match v with True -> u | False -> (0, 1))) in let _ = Two (x, 1) in True) ?|},
  "Integer 1", "(let _ = c in 1)";
  (* No filling can use the [z] whose type the package decides. *)
  {|let f = fun u z -> let k = efunction y -> (match y with True -> 0 | False -> (match u with True -> z | False -> 1)) in let z = True in ?|},
  "any type", "z";
]

(* The conditions on what follows a let whose package can have no value (#1337).
   Each program has its report, the fillings that inference accepts, and those
   that it refuses. *)
let conditional_reports = [
  (* The accepted fillings make [u] negative, or [x] positive where [u] is not. *)
  {|let f = fun u -> (fun x -> let _ = below x 3 in let a = root u in let _ = below 1 x in 0) ?|},
  "Integer k, k ≤ 3, 0 ≤ n ⟹ 1 ≤ k",
  ["(let _ = positive (neg u + neg 1) in minus)"; "(u + 1)"; "u"], ["zero"; "four"];
  {|let f = fun u -> (fun x -> let _ = below x 3 in let a = root u in let b = a in let _ = below 1 x in 0) ?|},
  "Integer k, k ≤ 3, 0 ≤ n ⟹ 1 ≤ k",
  ["(let _ = positive (neg u + neg 1) in minus)"; "(u + 1)"; "u"], ["zero"; "four"];
  (* [span 4] has no value, so the last bound asks for nothing. *)
  {|let f = fun u -> (fun x -> let _ = Two (x, 4) in let (a, b) = span x in let _ = Two (x, 4) in let _ = below x 3 in 0) ?|},
  "Integer 4", ["four"], ["zero"];
  {|let f = fun u -> (fun x -> let a = root u in let b = a in let (a, b) = span u in let _ = (match u with y when u <= 3 -> (let _ = positive (neg x) in 0) | _ -> 0) in 0) ?|},
  "Integer k, n ≤ 3 ∧ 0 ≤ n ⟹ 0 ≤ -k", ["minus"; "(neg u)"], ["1"];
  (* The second package has a value wherever the first one does. *)
  {|let f = fun u -> (fun x -> let a = root u in let b = root a in let _ = below 1 x in 0) ?|},
  "Integer k, 0 ≤ n ⟹ 1 ≤ k", ["four"; "(u + 1)"], ["zero"];
  (* The filling can use [a] of the first package, so only the second one can
     lack a value for what it computes. *)
  {|let f = fun u -> let a = root u in (fun x -> let b = span a in let _ = below 1 x in 0) ?|},
  "Integer k, i ≤ 3 ⟹ 1 ≤ k", ["(four + neg a)"; "(a + 1)"], ["zero"];
  {|let f = fun u -> let a = root u in let c = a + 1 in let a = 0 in (fun x -> let b = span c in let _ = below 1 x in 0) ?|},
  "Integer k, i ≤ 2 ⟹ 1 ≤ k", ["(four + neg c)"; "c"], ["zero"];
  (* What the first package proves of [a] asks nothing of the hole. *)
  {|let f = fun u -> (fun x -> let a = root u in let (b, c) = span u in let _ = positive a in let _ = below 1 x in 0) ?|},
  "Integer k, n ≤ 3 ∧ 0 ≤ n ⟹ 1 ≤ k", ["four"; "(u + 1)"], ["zero"];
  (* [positive (neg a)] has to hold for every value of [a], up to the index of
     [u] (#1383). That proves the equation on [u]. *)
  {|let f = fun u -> (fun x -> let _ = Two (x, 0) in let a = root u in let _ = positive (neg a) in let _ = Two (x, u) in 0) ?|},
  "Integer 0, n ≤ 0",
  ["0"; "(let _ = positive (neg u + -1) in 0)"], ["four"; "(let _ = positive (u + -1) in 0)"];
  {|let f = fun u v -> (fun x -> let _ = Two (x, 0) in let a = root v in positive u) ?|},
  "Integer 0, 0 ≤ n ⟹ 0 ≤ k",
  ["0"; "(let _ = positive (neg v + -1) in let _ = positive (neg u + -1) in 0)"],
  ["(let _ = positive (neg u + -1) in 0)"];
  (* The same in a match arm, which has to stay reachable. *)
  {|let f = fun u v -> (fun x -> let _ = Two (x, 0) in match v with y when v <= 3 -> positive u | _ -> True) ?|},
  "Integer 0, n ≤ 3 ⟹ 0 ≤ k",
  ["0"; "(let _ = positive (u + v) in 0)"], ["(let _ = positive (neg u + -1) in 0)"];
  (* The first requirement proves the second one. *)
  {|let f = fun u v -> (fun x -> let _ = positive u in let a = root v in let _ = positive u in below 1 x) ?|},
  "Integer i, 0 ≤ k, 0 ≤ n ⟹ 1 ≤ i", ["four"], ["zero"];
  (* The report of a guard leaves out what is asked of [u]. The comparison that
     it suggests cannot break that, but the precondition of a call can. *)
  {|external let nonneg_id : ∀n[0 ≤ n]. Integer n → Integer n = "fun x -> x"
let f = fun u v -> (fun x -> let a = root v in positive u) (if ? then positive v else True)|},
  "any type", ["0 <= v"], ["nonneg_id (neg u + -1) <= nonneg_id v"];
  (* What follows the let does not show that the package has a value. What comes
     before it is asked in any case. *)
  {|let f = fun u -> (fun x -> let a = root u in let _ = positive u in let _ = below 1 x in 0) ?|},
  "Integer k, 0 ≤ n ⟹ 1 ≤ k", ["four"; "(let _ = positive (neg u + -1) in minus)"], ["zero"];
  {|let f = fun u -> (fun x -> let _ = below 1 x in let a = root u in let _ = below x 3 in 0) ?|},
  "Integer k, 1 ≤ k, 0 ≤ n ⟹ k ≤ 3", ["1"; "(let _ = positive (neg u + -1) in four)"], ["zero"];
  (* The bound holds where typing puts it, in the body of [g]. *)
  {|let f = fun u -> (fun x -> let g = fun y -> (let a = root u in below 1 x) in let _ = g 0 in 0) ?|},
  "Integer k, 0 ≤ n ⟹ 1 ≤ k", ["four"; "(u + 1)"], ["zero"];
  (* Beside a match that inference packs, whole and branch by branch. *)
  {|let f = fun u -> (fun x -> let k = efunction y -> (match y with True -> 0 | False -> 1) in let a = root u in let _ = below 1 x in 0) ?|},
  "Integer k, 0 ≤ n ⟹ 1 ≤ k", ["four"; "(u + 1)"], ["zero"];
  {|let f = fun u z -> (fun x -> let k = efunction y -> (match y with True -> pk z | False -> pk z) in let a = root u in let _ = below 1 x in 0) ?|},
  "Integer i, 0 ≤ k ⟹ 1 ≤ i", ["four"; "(u + 1)"], ["zero"];
  {|let f : ∀n. Integer n → Bool = fun u -> (fun x -> let a = root u in let _ = below 1 x in True) ?|},
  "Integer k, 0 ≤ n ⟹ 1 ≤ k", ["four"; "(u + 1)"], ["zero"];
  (* The arm can run only where [root u] has a value, and the report cannot say
     that [u + 1 <= x] is asked only there. *)
  {|let f = fun u -> (fun x -> let a = root u in match u with y when x <= u -> assert false | _ -> 0) ?|},
  "unavailable: hole requirement depends on an unresolved branch",
  ["(u + 1)"; "(let _ = positive (neg u + -1) in u)"], ["u"];
  (* The guard has a precondition of its own. *)
  {|external let nonneg_id : ∀n[0 ≤ n]. Integer n → Integer n = "fun x -> x"
let f = fun u -> (fun x -> let a = root u in match x with y when x <= nonneg_id 0 -> assert false | _ -> 1) ?|},
  "unavailable: hole requirement depends on an unresolved branch",
  ["four"; "(u + 1)"], ["zero"];
]

(* Requirements on an index of the caller, in the form of the list above (#1383). *)
let caller_reports = [
  (* The programs of #1420, besides the one with [g] below. *)
  {|let f = fun u -> let rec y = fun z -> ? in positive u|},
  "any type, 0 ≤ n", ["0"], ["(let _ = positive (neg u + -1) in 0)"];
  {|external let pos : ∀n[4 ≤ n]. Cell n → Bool = "fun _ -> true"
let f = fun l -> (fun x -> let _ = pos l in 0) ?|},
  "any type, 4 ≤ n", ["0"], ["(let _ = below (content l) 3 in 0)"];
  (* On the value of an opened package, which the filling cannot use. *)
  {|let f = fun u -> (fun x -> let a = root u in positive (neg a)) ?|},
  "any type, n ≤ 0",
  ["0"; "(let _ = positive (neg u) in 0)"], ["(let _ = positive (u + -1) in 0)"];
  {|let f = fun u v -> (fun x -> let a = root u in below a v) ?|},
  "any type, 0 ≤ k ⟹ k ≤ n",
  ["0"; "(let _ = positive (neg u + -1) in let _ = positive (neg v + -9) in 0)"],
  ["(let _ = below (v + 1) u in 0)"];
  (* The hole's own index can be on the other side. *)
  {|let f = fun u -> (fun x -> let a = root u in below a x) ?|},
  "Integer k, 0 ≤ n ⟹ n ≤ k",
  ["u"; "(u + 1)"; "(let _ = positive (neg u + -1) in minus)"], ["(u + -1)"];
  (* A bound on the smaller of two values. *)
  {|let f = fun u v -> (fun x -> let (a, b) = span u in below v a) ?|},
  "any type, k ≤ 3 ⟹ n ≤ k",
  ["0"; "(let _ = below 4 u in let _ = below u v in 0)"], ["(let _ = below (u + 1) v in 0)"];
  (* The second of two packages with nothing to link them (#1384). The search
     gives up on the filling that breaks the requirement, so [filled_types] has
     the type that shows it. *)
  {|let f = fun u -> (fun x -> let a = root u in let b = root u in let _ = positive (neg b) in 0) ?|},
  "any type, n ≤ 0", ["0"; "u"], [];
  (* A second package can narrow the first one's value. Here only 0 is left, so
     nothing is asked of [u]. The search gives up on the fillings that break the
     next two, so those show nothing. *)
  {|let f = fun u -> (fun x -> let a = root u in let b = root (neg a) in positive (neg a)) ?|},
  "any type", ["0"; "(let _ = positive (u + -1) in 0)"], [];
  {|let f = fun u v -> (fun x -> let a = root u in let (b, c) = span a in below a v) ?|},
  "any type, 0 ≤ k ∧ n ≤ 2 ⟹ k ≤ n",
  ["0"; "(let _ = below 9 u in let _ = below 3 v in 0)"], [];
  {|let f = fun u v -> (fun x -> let a = root u in let b = root a in below b v) ?|},
  "any type, 0 ≤ k ⟹ k ≤ n", ["0"; "(let _ = below u v in 0)"], [];
  (* An arm around it, and another package beside it. Where a filling asks for a
     positive [u] in the first program, the search stops at a limit, so that shows
     nothing. *)
  {|let f = fun u v -> (fun x -> match v with y when v <= 3 -> (let a = root u in positive (neg a)) | _ -> True) ?|},
  "any type, n ≤ 3 ⟹ k ≤ 0",
  ["0"; "(let _ = below v 9 in 0)"; "(let _ = positive (neg u + -1) in 0)"], [];
  {|let f = fun u v -> (fun x -> let a = root u in let b = root v in positive (neg a)) ?|},
  "any type, 0 ≤ n ⟹ k ≤ 0",
  ["0"; "(let _ = positive (neg v + -1) in 0)"], ["(let _ = positive (u + -1) in 0)"];
  (* Beneath a guard on the value, which can also be all that mentions it. The
     search gives up on the fillings that break the first two. The types in
     [filled_types] show that inference asks for the requirement. *)
  {|let f = fun u -> (fun x -> let a = root u in match a with w when a <= 1 -> positive (neg a) | _ -> True) ?|},
  "any type, n ≤ 0", ["0"], [];
  {|let f = fun u -> let y = ? in let a = root u in match a with w when a <= 1 -> positive (neg a) | _ -> True|},
  "any type, n ≤ 0", ["0"; "(root (neg u))"], [];
  {|let f = fun u v -> let y = ? in let a = root u in match a with w when 1 <= a -> positive v | _ -> True|},
  "any type, 1 ≤ k ⟹ 0 ≤ n", ["0"; "(root v)"], ["(let _ = positive (neg v + -1) in 0)"];
  {|let f = fun u -> (fun x -> let a = root u in match a with w when 1 <= a -> positive x | _ -> True) ?|},
  "Integer k, 1 ≤ n ⟹ 0 ≤ k", ["0"; "(neg u + 1)"], ["(let _ = positive (u + -1) in minus)"];
  {|let f = fun u -> (fun x -> let a = root u in match a with w when 1 <= a -> assert false | _ -> True) ?|},
  "any type, n ≤ 0", ["0"], ["(let _ = positive (u + -1) in 0)"];
  {|let f = fun u -> (fun x -> let a = root u in match a with w when x <= a -> assert false | _ -> True) ?|},
  "Integer k, 0 ≤ n ⟹ n + 1 ≤ k", ["(u + 1)"; "u"], ["0"];
  (* From an [assert false] arm. *)
  {|let f = fun u -> (fun x -> match u with y when u <= 3 -> assert false | _ -> 1) ?|},
  "any type, 4 ≤ n",
  ["0"; "(let _ = positive (u + -5) in 0)"], ["(let _ = positive (neg u) in 0)"];
  {|let f = fun u v -> (fun x -> match u with y when u <= v -> assert false | _ -> 1) ?|},
  "any type, n + 1 ≤ k",
  ["0"; "(let _ = below (v + 5) u in 0)"], ["(let _ = below u v in 0)"];
  (* The hole does not decide whether the arm runs, so it can still have any type. *)
  {|let f = fun u -> (fun x -> match u with y when u <= 3 -> assert false | _ -> (let a = root u in x)) ?|},
  "any type, 4 ≤ n", ["0"; "True"], ["(let _ = positive (neg u) in 0)"];
  (* From the body of a let that binds the hole. The last filling of each returns
     a package that has a value only where the requirement holds. *)
  {|let f = fun u -> let y = ? in positive u|},
  "any type, 0 ≤ n",
  ["0"; "(let _ = positive (u + -1) in 0)"; "(root u)"], ["(let _ = positive (neg u + -1) in 0)"];
  {|let f = fun u v -> let y = ? in let a = root v in positive u|},
  "any type, 0 ≤ n ⟹ 0 ≤ k",
  ["0"; "(let _ = positive (neg v + -1) in let _ = positive (neg u + -1) in 0)"; "(root u)"],
  ["(let _ = positive (neg u + -1) in 0)"];
  {|let f = fun u v -> let y = ? in match u with y when u <= 3 -> positive v | _ -> True|},
  "any type, k ≤ 3 ⟹ 0 ≤ n",
  ["0"; "(root v)"], ["(let _ = positive (neg v + -1) in 0)"];
  {|let f = fun u -> let y = ? in match u with y when u <= 3 -> assert false | _ -> 1|},
  "any type, 4 ≤ n",
  ["0"; "(root (u + -4))"], ["(let _ = below u 3 in 0)"];
  {|let f = fun u -> let y = ? in let a = root u in positive (neg a)|},
  "any type, n ≤ 0",
  ["0"; "(root (neg u))"], ["(let _ = positive (u + -1) in 0)"];
  (* The hole is only a part of what the let binds, or an argument in it. *)
  {|let f = fun u -> let (y, z) = (?, 0) in positive u|},
  "any type, 0 ≤ n", ["0"], ["(let _ = positive (neg u + -1) in 0)"];
  {|let f = fun u -> let y = (fun x -> below 2 x) ? in positive u|},
  "Integer k, 0 ≤ n, 2 ≤ k", ["four"], ["zero"; "(let _ = positive (neg u + -1) in four)"];
  (* The body of the inner let proves a part of the arm's condition. *)
  {|let f = fun u v -> let y = (let z = ? in positive u) in match v with w when 0 <= u && v <= 3 -> assert false | _ -> 1|},
  "any type, 4 ≤ n, 0 ≤ k",
  ["0"; "(let _ = below 6 v in 0)"], ["(let _ = below v 3 in 0)"];
  (* On the value of a package opened around the hole (#1384). A filling can use
     the value, which changes nothing where the hole's own index has no part. *)
  {|let f = fun u -> let c = root u in (fun x -> let _ = below c 3 in 0) ?|},
  "any type, n ≤ 3",
  ["0"; "c"; "(let _ = below c 2 in 0)"], ["(let _ = positive (u + -4) in 0)"];
  {|let f = fun u -> let a = root u in (fun x -> positive (neg a)) ?|},
  "any type, n ≤ 0", ["0"; "a"], ["(let _ = positive (u + -1) in 0)"];
  {|let f = fun u -> let c = root u in (fun x -> let _ = below u 3 in 0) ?|},
  "any type, n ≤ 3", ["0"; "c"], ["(let _ = positive (u + -4) in 0)"];
  {|let f = fun u v -> let c = root u in (fun x -> let _ = below c v in 0) ?|},
  "any type, k ≤ n", ["0"; "c"], ["(let _ = below v (u + -1) in 0)"];
  {|let f = fun u v -> let c = root u in (fun x -> match v with w when v <= 5 -> below c 3 | _ -> True) ?|},
  "any type, n ≤ 5 ⟹ k ≤ 3", ["0"; "c"], [];
  {|let f = fun u -> let c = root u in (fun x -> match c with w when 4 <= c -> assert false | _ -> 0) ?|},
  "any type, n ≤ 3", ["0"; "c"], ["(let _ = positive (u + -4) in 0)"];
  (* What asks something of the hole keeps the value, since a filling can use it. *)
  {|let f = fun u -> let c = root u in (fun x -> let _ = below c 3 in below c x) ?|},
  "Integer k, i ≤ k, n ≤ 3", ["c"; "u"; "four"], ["minus"];
  (* The last filling has a value only for some values of [c], also where [u] is
     more than 3. So the requirement stays on [c]. *)
  {|let f = fun u -> let c = root u in let y = ? in below c 3|},
  "any type, k ≤ 3",
  ["0"; "c"; "(root (3 + neg c))"], ["(let _ = positive (c + -4) in 0)"];
  (* A second package opened beneath the hole's function. *)
  {|let f = fun u -> let a = root u in let b = root (neg a) in (fun x -> positive (neg a)) ?|},
  "any type", ["0"; "b"; "(let _ = positive (u + -1) in 0)"], [];
  (* Beneath a pattern that fixes a type of the callers. *)
  {|datacons TUnit : Tag ()
let f = fun u w -> (fun x -> match w with TBool -> positive u | TUnit -> True) ?|},
  "any type, a = Bool ⟹ 0 ≤ n",
  ["0"; "w"; "(let _ = positive u in 0)"], ["(let _ = positive (neg u + -1) in 0)"];
  {|let f = fun u w -> (fun x -> match w with TBool -> (match u with y when u <= 9 -> below 2 u | _ -> True) | TInt -> True) ?|},
  "any type, a = Bool ∧ n ≤ 9 ⟹ 2 ≤ n", ["0"; "w"], ["(let _ = below u 1 in 0)"];
  (* The type that the pattern fixes has the index that the callers' type names. *)
  {|datatype Sized : type * int
datacons Num : ∀k. Sized (Integer k, k)
datacons Flag : ∀k. Sized (Bool, k)
let f = fun u w -> (fun x -> match w with Num -> positive u | Flag -> True) ?|},
  "any type, a = (Integer n) ⟹ 0 ≤ k",
  ["0"; "w"], ["(let _ = positive (neg u + -1) in 0)"];
  {|let f = fun u w -> let y = ? in match w with TBool -> positive u | TInt -> True|},
  "any type, a = Bool ⟹ 0 ≤ n",
  ["0"; "w"; "(root u)"], ["(let _ = positive (neg u + -1) in 0)"];
  (* From the body of an inferred local definition, and from its use (#1419). *)
  {|let f = fun u -> let y = ? in let rec g = fun w -> positive u in 0|},
  "any type, 0 ≤ n", ["0"; "(root u)"], ["(let _ = positive (neg u + -1) in 0)"];
  {|let f = fun u v -> let y = ? in let rec g = fun w -> positive w in g v|},
  "any type, 0 ≤ n",
  ["0"; "(let _ = positive (neg u + -1) in 0)"], ["(let _ = positive (neg v + -1) in 0)"];
  (* The body has [k ≤ w] for each argument [w] that a use gives. *)
  {|let f = fun u v -> let y = ? in let rec g = fun w -> below u w in g v|},
  "any type, k ≤ n", ["0"; "u"], ["(let _ = below (v + 1) u in 0)"];
  {|let f = fun u -> let y = ? in let k = efunction z -> let _ = positive z in z in let r = k u in 0|},
  "any type, 0 ≤ n", ["0"], ["(let _ = positive (neg u + -1) in 0)"];
  (* Nothing uses the definition, which bounds only its own argument. *)
  {|let f = fun u -> let y = ? in let rec g = fun w -> positive w in 0|},
  "any type", ["0"; "(let _ = positive (neg u + -1) in 0)"], [];
  (* Through a pattern: of a pair with the hole, of a pair that a package holds,
     of a constructor. *)
  {|let f = fun u -> let p = (?, u) in let (a, b) = p in positive b|},
  "any type, 0 ≤ n", ["0"; "(root u)"], ["(let _ = positive (neg u + -1) in 0)"];
  {|let f = fun u -> let y = ? in let (c, d) = pk u in positive c|},
  "any type, 0 ≤ n", ["0"; "(pk u)"], ["(let _ = positive (neg u + -1) in 0)"];
  {|let f = fun u -> let y = ? in let q = Cell u in match q with Cell x -> (assert num x <= 3; 0)|},
  "any type, n ≤ 3", ["0"; "(root (3 + neg u))"], ["(let _ = below 4 u in 0)"];
  (* A bound from above on the greater of [u] and 0 holds for both. *)
  {|let f = fun u -> (fun x -> let _ = positive x in let a = upz u in below a 3) ?|},
  "Integer k, 0 ≤ k, n ≤ 3",
  ["0"; "(let _ = positive (neg u + -1) in four)"], ["(let _ = below 4 u in 0)"; "minus"];
  (* An equation between two inputs. *)
  {|let f = fun u v -> let _ = u + v in let rec h = (?, 2 * u) in let _ = Two (h, (0, 3 * v)) in 0|},
  "Integer 0, 3 n = 2 i",
  ["0"; "(let _ = below (3 * v) (2 * u) in 0)"], ["(let _ = below (3 * v + 1) (2 * u) in 0)"];
  {|let f = fun u v -> let _ = u + v in let y = ? in let rec h = (0, 2 * u) in let _ = Two (h, (0, 3 * v)) in 0|},
  "any type, 3 n = 2 i",
  ["0"; "(let _ = below (3 * v) (2 * u) in 0)"], ["(let _ = below (3 * v + 1) (2 * u) in 0)"];
  {|let f = fun u v -> let _ = u + v in let y = ? in match v with w when u <= 5 -> (let _ = Two (2 * u, 3 * v) in True) | _ -> True|},
  "any type, i ≤ 5 ⟹ 3 n = 2 i", ["0"], ["(let _ = below (3 * v + 1) (2 * u) in 0)"];
  (* Beside a match that inference packs. *)
  {|let f = fun u v -> (fun x -> let k = efunction y -> (match y with True -> pk u | False -> pk u) in let _ = Two (x, True) in positive v) ?|},
  "Bool, 0 ≤ n", ["True"], ["(let _ = positive (neg v + -1) in True)"];
  (* The report says so where it cannot state what is asked: a bound on [v] where
     the greater of [u] and 0 is at least 2, and what an arm has to put into a
     package. The search gives up on fillings that break them, so [filled_types]
     has the types that show it. *)
  {|let f = fun u v -> let y = ? in let a = upz u in match a with w when 2 <= a -> positive v | _ -> True|},
  "any type, " ^ leaves_out,
  ["0"], [];
  {|let f = fun u b -> let y = ? in let r = (ematch b with True -> pk u | False -> pk 3) in let (c, d) = r in positive c|},
  "any type, " ^ leaves_out, ["0"], [];
  (* The reading does not follow [k]. With the hole open, inference asks for a
     nonnegative [u], and the report cannot tell that [0] frees it. *)
  {|let f = fun u -> (fun x -> let k = efunction y -> x in (match u with y when u <= 3 -> below x 3 | _ -> positive x)) ?|},
  "Integer k, 0 ≤ k, n ≤ 3 ⟹ k ≤ 3, " ^ leaves_out, ["0"], ["four"];
  (* Nothing is left out here. The fact is the package's own, or the first call
     has asked for what the arm needs. *)
  {|let f = fun u b -> let y = ? in let r = (ematch b with True -> pk u | False -> pk 3) in let (c, d) = r in positive d|},
  "any type", ["0"; "(let _ = positive (neg u + -1) in 0)"], [];
  {|let f = fun u b -> let _ = positive u in let y = ? in let r = (ematch b with True -> pk u | False -> pk 3) in let (c, d) = r in positive c|},
  "any type", ["0"], ["(let _ = positive (neg u + -1) in 0)"];
]

let check_conditional_report (source, report, fit, unfit) =
  let source = package_functions ^ source in
  assert_equal ~msg:source ~printer:Fun.id report
    (Option.fold ~none:"no report" ~some:show_report (report_of source));
  let check outcome filling =
    assert_equal ~msg:(filling ^ " in " ^ source) ~printer:show_outcome outcome
      (fst (infer_filled (filled_in_scope source filling))) in
  List.iter (check Accepted) fit;
  (* A search that gives up would not show that inference refuses the filling. *)
  List.iter (check Out_of_range) unfit

(* Programs with the reports of their holes, a filling for each hole, and the
   type that inference then finds (#1383). *)
let filled_types = [
  {|let f = fun u -> (fun x -> let a = root u in let b = root u in let _ = positive (neg b) in 0) ?|},
  ["any type, n ≤ 0"], ["0"], "∀n[n ≤ 0]. Integer n → Integer 0";
  {|let f = fun u -> (fun x -> let a = root u in match a with w when a <= 1 -> positive (neg a) | _ -> True) ?|},
  ["any type, n ≤ 0"], ["0"], "∀n[n ≤ 0]. Integer n → Bool";
  {|let f = fun u -> let y = ? in let a = root u in match a with w when a <= 1 -> positive (neg a) | _ -> True|},
  ["any type, n ≤ 0"], ["0"], "∀n[n ≤ 0]. Integer n → Bool";
  {|let f = fun u v -> let y = ? in let a = upz u in match a with w when 2 <= a -> positive v | _ -> True|},
  ["any type, " ^ leaves_out], ["0"], "∀k, n[0 ≤ n]. Integer k → Integer n → Bool";
  {|let f = fun u b -> let y = ? in let r = (ematch b with True -> pk u | False -> pk 3) in let (c, d) = r in positive c|},
  ["any type, " ^ leaves_out], ["0"], "∀n[0 ≤ n]. Integer n → Bool → Bool";
  (* [b] can be anything up to the greater of [u] and 0. Some [b] is at most 3
     whatever [u] is, which says nothing of the others. *)
  {|external let cap : ∀n. Integer n → ∃i, k[i = max (n, 0) ∧ 0 ≤ k ∧ k ≤ i]. (Integer i, Integer k) = "fun x -> (max x 0, 0)"
let f = fun u -> let y = ? in let (a, b) = cap u in below b 3|},
  ["any type, " ^ leaves_out], ["0"], "∀n[n ≤ 3]. Integer n → Bool";
  (* The sum is at most 3 for all values of the package only with [n ≤ 2]. For
     [n = 3] it is for some. *)
  {|external let near : ∀n. Integer n → ∃i, k[i = max (n, 0) ∧ 0 ≤ k ∧ k ≤ 1]. (Integer i, Integer k) = "fun x -> (max x 0, 0)"
let f = fun u -> let y = ? in let (a, b) = near u in below (a + b) 3|},
  ["any type, " ^ leaves_out], ["0"], "∀n[n ≤ 2]. Integer n → Bool";
  (* These extrema give [k] no integer for every [n]: it cannot be [1/2], nor can
     [k] and [i] define each other. In the last program they do have values. *)
  {|external let probe : ∀n, k[k = max (n, 1/2)]. Integer n → Bool = "fun _ -> true"
let f = fun u -> let y = ? in probe u|},
  ["any type, " ^ leaves_out], ["0"], "∀k, n[n ≤ k ∧ 1 ≤ k ∧ k=max (n, (1/2))]. Integer n → Bool";
  {|external let probe : ∀n, i, k[k = max (i + n, 0) ∧ i = max (k, 0)]. Integer n → Bool = "fun _ -> true"
let f = fun u -> let y = ? in probe u|},
  ["any type, " ^ leaves_out], ["0"], "∀n[n ≤ 0]. Integer n → Bool";
  {|external let probe : ∀n, i, k[k = max (n, 0) ∧ i = max (k + n, 1)]. Integer n → Bool = "fun _ -> true"
let f = fun u -> let y = ? in probe u|},
  ["any type"], ["0"], "∀n. Integer n → Bool";
]

(* The same for programs with several holes. A report states what no filling of
   another hole removes (#1421). A filling can be a package that has a value only
   for some inputs. What follows then asks nothing of the others. *)
let filled_together = [
  {|let f = fun u -> (fun x -> let b = ? in positive u) ?|},
  ["any type, 0 ≤ n"; "any type, " ^ leaves_out], ["root u"; "0"], "∀n. Integer n → Bool";
  {|let f = fun u -> (fun x -> let b = ? in positive x) ?|},
  ["any type, 0 ≤ n"; "Integer n, " ^ leaves_out], ["root x"; "u"], "∀n. Integer n → Bool";
  (* The second hole has a value only where the first has. *)
  {|let f = fun u -> let a = ? in let b = ? in positive u|},
  ["any type, " ^ leaves_out; "any type, 0 ≤ n"], ["0"; "root u"], "∀n. Integer n → Bool";
  {|let f = fun u -> (fun x -> let b = ? in let a = root u in match a with w when a <= 1 -> positive (neg a) | _ -> True) ?|},
  ["any type, n ≤ 0"; "unavailable: hole requirement depends on an unresolved branch"],
  ["root (neg u)"; "0"], "∀n. Integer n → Bool";
  {|let f = fun u -> let c = root u in (fun x -> let b = ? in below c 3) ?|},
  ["any type, k ≤ 3"; "unavailable: hole requirement may restrict an index or a type that a caller chooses"],
  ["root (3 + neg c)"; "0"], "∀n. Integer n → Bool";
  {|let f = fun u w -> (fun x -> let b = ? in match w with TBool -> positive u | TInt -> True) ?|},
  ["any type, a = Bool ⟹ 0 ≤ n"; "unavailable: hole requirement depends on an unresolved branch"],
  ["root u"; "0"], "∀n, a. Integer n → Tag a → Bool";
  {|let f = fun u v -> (fun x -> let b = ? in let a = root u in match a with w when 1 <= a -> positive v | _ -> True) ?|},
  ["any type, 1 ≤ k ⟹ 0 ≤ n"; "unavailable: hole requirement depends on an unresolved branch"],
  ["root v"; "0"], "∀k, n. Integer k → Integer n → Bool";
  {|let f = fun u -> (fun x -> let b = ? in let a = root u in positive (neg a)) ?|},
  ["any type, n ≤ 0"; "any type, " ^ leaves_out], ["root (neg u)"; "0"], "∀n. Integer n → Bool";
  {|let f = fun u -> (fun x -> let b = ? in match u with y when u <= 3 -> assert false | _ -> True) ?|},
  ["any type, 4 ≤ n"; "any type, " ^ leaves_out], ["root (u + -4)"; "0"], "∀n. Integer n → Bool";
  {|let f = fun u -> (fun x -> let b = ? in match u with y when u <= 10 -> positive x | _ -> True) ?|},
  ["any type, n ≤ 10 ⟹ 0 ≤ k"; "Integer k, " ^ leaves_out], ["root x"; "u"], "∀n. Integer n → Bool";
  (* The package can come from a function, and through another binder. *)
  {|let f = fun u -> (fun x -> let g = fun z -> ? in let b = g 0 in positive x) ?|},
  ["any type, 0 ≤ n"; "Integer n, " ^ leaves_out], ["root x"; "u"], "∀n. Integer n → Bool";
  {|let f = fun u -> (fun x -> let b = root (content (Cell ?)) in positive u) ?|},
  ["unavailable: hole requirement depends on an unresolved branch"; "any type, " ^ leaves_out],
  ["u"; "0"], "∀n. Integer n → Bool";
  {|let f = fun u -> (fun x -> let p = (?, 0) in let q = p in let (a, _) = q in let c = a in positive u) ?|},
  ["any type, 0 ≤ n"; "any type, " ^ leaves_out], ["root u"; "0"], "∀n. Integer n → Bool";
  {|let f = fun u -> let g = ? in (fun x -> let b = g 0 in positive u) ?|},
  ["unavailable: hole requirement depends on a later use of its result"; "any type, " ^ leaves_out],
  ["(fun z -> root u)"; "0"], "∀n. Integer n → Bool";
  {|let f = fun u -> (fun x -> let b = (let _ = x in (fun z -> ?) 0) in positive u) ?|},
  ["any type, 0 ≤ n"; "any type, " ^ leaves_out], ["root u"; "0"], "∀n. Integer n → Bool";
  (* Two patterns lie between the hole and the last [let]. Inference still asks
     for [0 ≤ n] here. The report does not count on that. *)
  {|let f = fun u -> (fun x -> let (a, _) = (let (i, j) = (0, 0) in (?, 0)) in let c = a in positive u) ?|},
  ["any type, 0 ≤ n"; "any type, " ^ leaves_out], ["root u"; "0"], "∀n[0 ≤ n]. Integer n → Bool";
  (* The same where each pattern fixes a type. *)
  {|let f = fun u v -> (fun x -> let (a, _) = (let TBool = v in (?, 0)) in let TBool = v in let c = a in positive u) ?|},
  ["any type, 0 ≤ n"; "any type, " ^ leaves_out], ["root u"; "0"],
  "∀n, a[0 ≤ n]. Integer n → Tag a → a";
  (* An empty package leaves nothing to ask of the index of [h], but [h] is still
     an integer. *)
  {|let f = fun u -> let rec h = ? in let other = ? in assert num h <= 3; True|},
  ["Integer n, " ^ leaves_out; "any type"], ["four"; "root minus"], "∀a. a → Bool";
  (* Only the two patterns together lead from the hole to [c]. *)
  {|let f : ∀n, a, b[_]. Integer n → Tag a → Tag b → Bool = fun u v w -> (fun x -> let (a, _) = (let TBool = v in (?, 0)) in let TBool = w in let c = a in positive u) ?|},
  ["any type, 0 ≤ n"; "any type, " ^ leaves_out], ["root u"; "0"],
  "∀n, a, b[0 ≤ n]. Integer n → Tag a → Tag b → Bool";
  (* A package can hold another, so [c] can open one too. *)
  {|external let nest : ∀n. Integer n → ∃.∃k[0 ≤ k ∧ k ≤ n]. Integer k = "fun x -> x"
let f = fun u -> let a = ? in let b = ? in let c = a in positive u|},
  ["any type, " ^ leaves_out; "any type, " ^ leaves_out], ["nest u"; "0"], "∀n. Integer n → Bool";
  (* The filling fixes the type of [g], and so that of [b]. *)
  {|let f = fun u g -> (fun x -> let _ = (?, 0) in let b = g u in positive u) ?|},
  ["any type, " ^ leaves_out; "any type, " ^ leaves_out], ["Two (g, root)"; "0"],
  "∀n. Integer n → (Integer n → ∃k[0 ≤ k ∧ k ≤ n].Integer k) → Bool";
  {|let f = fun u -> (fun x -> let b = ? in let (c, d) = u in positive x) ?|},
  ["any type, " ^ leaves_out; "Integer n, " ^ leaves_out],
  ["Two ((fun z -> u), (fun z -> span 4))"; "minus"],
  "∃i, k[4 ≤ i ∧ i ≤ k ∧ k ≤ 3].(Integer i, Integer k) → Bool";
  (* The body that is left out has an arm that [0] and [4] make unreachable. *)
  {|let f = fun u -> (fun x -> let b = ? in let m = function y when x <= 1 -> True | _ -> False in positive x) ?|},
  ["any type, 0 ≤ n"; "Integer n, " ^ decides_arm ^ "; " ^ leaves_out], ["root x"; "u"],
  "∀n. Integer n → Bool";
  {|let f = fun u -> let y = ? in let g = fun w -> let b = ? in positive w in g u|},
  ["any type, " ^ leaves_out; "any type, 0 ≤ n"], ["0"; "root w"], "∀n. Integer n → Bool";
  (* Inference does not find that [g] returns a package. The report does not
     count on that. *)
  {|let f = fun u -> (fun x -> let rec g = fun z -> ? in let b = g 0 in positive u) ?|},
  ["any type, 0 ≤ n"; "any type, " ^ leaves_out], ["root u"; "0"], "∀n[0 ≤ n]. Integer n → Bool";
  (* A filling removes the index of the goal (#1527). *)
  {|let f = fun u -> (fun x -> let b = ? in let _ = Two (x, 0) in 0) ?|},
  ["any type"; "Integer n, " ^ leaves_out], ["root minus"; "four"], "∀n, a. a → Integer n";
  {|let f = fun u -> (fun x -> let b = ? in let _ = Two (x, 2 * u) in 0) ?|},
  ["any type"; "Integer k, " ^ leaves_out], ["root minus"; "four"],
  "∀k, n. Integer k → Integer n";
  (* The body has a type for the goal only beneath a pattern, or only in a call. *)
  {|let f = fun u -> let _ = (match u with True -> (let rec h = ? in let other = ? in let _ = Two (2 * h, 8) in 0) | False -> 0) in 0|},
  ["Integer n, " ^ leaves_out; "any type"], ["minus"; "root minus"], "Bool → Integer 0";
  {|let f = fun u -> let h = ? in let other = ? in let m = fun y -> (let (a, _) = (h, 0) in let _ = Two (a, 0) in 0) in 0|},
  ["Integer n, " ^ leaves_out; "any type"], ["four"; "root minus"], "∀a. a → Integer 0";
  {|let f = fun u -> (fun x -> let (a, b) = ? in let _ = Two (x, u) in let _ = below 1 x in 0) ?|},
  ["(a, b), 1 ≤ n"; "Integer k, " ^ leaves_out], ["(root minus, 0)"; "four"], "Integer 4 → Integer 0";
  (* The name keeps its type, but what [h] asks of its argument goes. *)
  {|let f = fun u -> let rec h = fun x -> let _ = positive x in x in let rec p = ? in let other = ? in let m = fun y -> h p in 0|},
  ["Integer n, " ^ leaves_out; "any type"], ["minus"; "root minus"], "∀n, a. a → Integer n";
  (* The note on an arm stays beside the other. *)
  {|let f = fun u -> let g = fun k -> (match u with True -> ? | False -> let giver = fun _ -> ? in let other = giver 0 in 0) in let (a, _) = ((g True), 0) in let m = function y when a <= 3 -> True | _ -> False in 0|},
  ["Integer n, " ^ decides_arm ^ "; " ^ leaves_out; "any type"], ["0"; "root minus"],
  "Bool → Integer 0";
  (* The index stays where the program asks for it before that [let]. *)
  {|let f = fun u -> (fun x -> let _ = Two (x, 0) in let b = ? in let _ = Two (x, 0) in 0) ?|},
  ["any type"; "Integer 0"], ["root minus"; "zero"], "∀n, a. a → Integer n";
  (* What [f] infers keeps the answer as it is. The goal is then opened alone. *)
  {|let f = fun u -> (fun x -> let k = efunction y -> (x, 0) in let b = ? in let _ = Two (x, 0) in True) ?|},
  ["any type"; "Integer n, " ^ leaves_out], ["root minus"; "four"], "∀a. a → Bool";
  {|let f = fun u -> (fun x -> let k = efunction y -> (x, 0) in let b = ? in let _ = (fun z -> Two (x, 2 * z)) in True) ?|},
  ["any type"; "Integer k, " ^ leaves_out], ["root minus"; "minus"], "∀a. a → Bool";
  (* The report names [u] and [x] alike before the goal is open. What the program
     asks of [x] could then seem to concern [u], so the note stands for it. *)
  {|let f = fun u -> (fun x -> let k = efunction y -> (x, 0) in let _ = positive x in let b = ? in let _ = Two (x, u) in True) ?|},
  ["any type"; "Integer k, " ^ leaves_out], ["root minus"; "four"], "∀n. Integer n → Bool";
  {|let f = fun u w -> (fun x -> let k = efunction y -> (x, 0) in let _ = positive x in let _ = (let a = root w in positive u) in let b = ? in let _ = Two (x, u) in True) ?|},
  ["any type"; "Integer i, " ^ leaves_out], ["root minus"; "four"],
  "∀k, n[0 ≤ k]. Integer k → Integer n → Bool";
  (* What the program asks before that [let] stays: two equal indices, also those of
     [u], which a filling frees too, and an index of an order. *)
  {|let f = fun u -> (fun x -> let k = efunction y -> (x, 0) in let m = fun z -> (let _ = z + 1 in Two (x, (z, z))) in let b = ? in let _ = Two (x, (0, 0)) in True) ?|},
  ["any type"; "(Integer n, Integer n), " ^ leaves_out], ["root minus"; "(four, four)"], "∀a. a → Bool";
  {|let f = fun u -> (fun x -> let k = efunction y -> (x, 0) in let _ = below u 9 in let _ = Two (x, (u, u)) in let b = ? in let _ = Two (x, (0, 0)) in True) ?|},
  ["any type"; "(Integer n, Integer n), " ^ leaves_out], ["root minus"; "(four, four)"], "Integer 4 → Bool";
  (* A local function captures [u]. *)
  {|let f = fun u -> let rec g = fun z -> u in (fun x -> let k = efunction y -> (x, 0) in let _ = Two (x, (u, u)) in let b = ? in let _ = Two (x, (0, 0)) in True) ?|},
  ["any type"; "(Integer n, Integer n), " ^ leaves_out], ["root minus"; "(four, four)"], "Integer 4 → Bool";
  {|let f = fun u -> let rec g = efunction z -> u in let rec i = fun z -> z + u in (fun x -> let _ = Two (x, (u, u)) in let b = ? in let _ = Two (x, (0, 0)) in True) ?|},
  ["any type"; "(Integer j, Integer m), " ^ leaves_out], ["root minus"; "(four, four)"], "Integer 4 → Bool";
  {|let f = fun u -> (fun x -> let k = efunction y -> (x, 0) in let rec g = fun z -> 0 in let m = fun z -> Two (x, (z, g True)) in let b = ? in let _ = Two (x, (0, 0)) in True) ?|},
  ["any type"; "(Integer n, Integer 0), " ^ leaves_out], ["root minus"; "(four, 0)"], "∀a. a → Bool";
  {|let f = fun u -> (fun x -> let k = efunction y -> (x, 0) in let m = fun z -> Two (x, (z, (match u with TBool -> 0 | TInt -> 0))) in let b = ? in let _ = Two (x, (0, 0)) in True) ?|},
  ["any type"; "(Integer n, Integer 0), " ^ leaves_out], ["root minus"; "(four, 0)"],
  "∀a. Tag a → Bool";
  (* The first [Two] is asked only where [root x] has a value. *)
  {|let f = fun u -> (fun x -> let _ = (let a = root x in let _ = Two (x, 4) in 0) in let b = ? in let _ = Two (x, 4) in 0) ?|},
  ["any type"; "Integer n, " ^ leaves_out], ["root minus"; "minus"], "∀n, a. a → Integer n";
  order ^ {|let f = fun u -> (fun x -> let k = efunction y -> (x, 0) in let m = fun z -> Two (x, (z, LLo)) in let b = ? in let _ = Two (x, (0, LLo)) in True) ?|},
  ["any type"; "(Integer n, Level Lo), " ^ leaves_out], ["root minus"; "(four, LLo)"], "∀a. a → Bool";
  (* [x] and [u] have one index only after that [let]. *)
  {|let f = fun u -> (fun x -> let _ = positive x in let b = ? in let _ = Two (x, u) in 0) ?|},
  ["any type"; "Integer k, 0 ≤ k, " ^ leaves_out], ["root minus"; "four"],
  "∀k, n. Integer k → Integer n";
  {|let f = fun u -> (fun x -> let _ = positive u in let b = ? in let _ = Two (x, u) in 0) ?|},
  ["any type"; "Integer k, 0 ≤ n, " ^ leaves_out], ["root minus"; "minus"],
  "∀k, n[0 ≤ k]. Integer k → Integer n";
  (* So do [x] and the argument of [m]. *)
  {|let f = fun u -> (fun x -> let m = fun y -> (match y with z when 3 <= y -> assert false | _ -> 1) in let k = fun z -> 1 in let _ = Two (m, k) in let b = ? in let _ = k x in positive x) ?|},
  ["any type, n + 1 ≤ 3, 0 ≤ n"; "Integer n, " ^ leaves_out], ["root minus"; "four"], "∀a. a → Bool";
  (* The package that [k] returns is inferred with the bound on [x] in it. The bound
     goes all the same, unless the program asks for it elsewhere. *)
  {|let f = fun u -> (fun x -> let other = ? in let k = efunction True -> 0 | False -> x in let r = k True in let _ = r + 1 in positive (neg x)) ?|},
  ["any type, 0 ≤ -n"; "Integer n, " ^ leaves_out], ["root (neg x)"; "u"], "∀n. Integer n → Bool";
  {|let f = fun u -> (fun x -> let k = efunction True -> x + 1 | False -> 0 in let q = (match u with True -> positive x | False -> True) in let other = ? in q) ?|},
  ["unavailable: hole requirement depends on an index or a type that inference picked";
   "Integer n, 0 ≤ n"], ["root minus"; "four"], "Bool → Bool";
  {|let f : ∀a, b. a → b → Bool = fun u z -> let k = efunction y -> (match y with True -> u | False -> z) in (fun x -> let _ = positive (neg x) in let other = ? in positive (neg x)) ?|},
  ["any type"; "Integer (-n), 0 ≤ n"], ["root minus"; "minus"], "∀a, b. a → b → Bool";
  (* The program uses the other hole as a function, so it is no package. *)
  {|let f = fun u -> (fun x -> let k = ? in let m = fun y -> (let r = k True in True) in positive x) ?|},
  ["Bool → b, 0 ≤ n"; "Integer n, 0 ≤ n"], ["(fun _ -> root minus)"; "0"], "∀a. a → Bool";
  {|let f = fun u -> (fun x -> let k = ? in let c = k in let m = fun y -> (let r = c True in True) in let _ = Two (x, 0) in 0) ?|},
  ["Bool → b"; "Integer 0"], ["(fun _ -> root minus)"; "0"], "∀a. a → Integer 0";
  {|let f = fun u -> (fun x -> let rec use = fun z -> (let r = z True in True) in let k = ? in let m = fun y -> use k in let _ = Two (x, 0) in 0) ?|},
  ["Bool → b"; "Integer 0"], ["(fun _ -> root minus)"; "0"], "∀a. a → Integer 0";
  (* Two calls give the equation before that [let]. *)
  {|let f = fun u -> let rec h = ? in let _ = Two (h, u) in let _ = Two (h, 0) in assert num h <= u; let m = ? in True|},
  ["Integer n, n = 0"; "any type"], ["zero"; "0"], "Integer 0 → Bool";
  (* The body asks only for the type of [h], which no filling changes. *)
  {|let f = fun u -> let rec h = ? in let other = ? in let _ = h + 1 in 0|},
  ["Integer n"; "any type"], ["four"; "root minus"], "∀n, a. a → Integer n";
  {|let f = fun u -> (fun x -> let other = ? in let m = fun y -> (let a = x in let _ = a + 1 in 0) in let _ = m 0 in 0) ?|},
  ["any type"; "Integer n"], ["root minus"; "four"], "∀n, a. a → Integer n";
  {|let f = fun u -> (fun x -> let m = fun y -> positive y in let other = ? in neg x) ?|},
  ["any type"; "Integer (-n)"], ["root minus"; "four"], "∀n, a. a → Integer n";
  (* What the program asks before that [let] stays. *)
  {|let f = fun u -> (fun x -> let _ = positive x in let b = ? in below 3 x) ?|},
  ["any type, 3 ≤ n"; "Integer n, 0 ≤ n, " ^ leaves_out], ["root (x + -3)"; "u"],
  "∀n[0 ≤ n]. Integer n → Bool";
  {|let f = fun u v -> (fun x -> let _ = Two (2 * u, 3 * v) in let b = ? in positive x) ?|},
  ["any type, 0 ≤ k"; "Integer k, 2 i = 3 n, " ^ leaves_out], ["root x"; "u"],
  "∀i, n[n = (2/3) i]. Integer i → Integer n → Bool";
  (* An equation is left out too. *)
  {|external let same : ∀n, k. Integer n → Integer k → ∃i[n = k]. Integer i = "fun x _ -> x"
let f = fun u v -> (fun x -> let b = ? in let _ = Two (2 * u, 3 * v) in 0) ?|},
  ["any type, 3 n = 2 i"; "any type, " ^ leaves_out], ["same (2 * u) (3 * v)"; "0"],
  "∀k, n. Integer k → Integer n → Integer 0";
  {|let f = fun u -> let c = root u in (fun x -> let _ = below x 3 in let b = ? in let (d, e) = pk u in let _ = positive e in 0) ?|},
  ["any type"; "Integer k, k ≤ 3"], ["0"; "0"], "∀n. Integer n → Integer 0";
  (* The reported hole can be the arms of a match. *)
  {|let f = fun u -> (fun x -> let b = ? in positive x) (match True with ?)|},
  ["any type, 0 ≤ n"; "Integer n, " ^ leaves_out], ["root x"; "True -> u | False -> u"],
  "∀n. Integer n → Bool";
  (* No filling of the other hole removes the requirement. The argument of a
     function is not a package, nor is a component of a pair that is not taken
     apart. A local function has a value whatever its body is. *)
  {|let f = fun u -> let y = ? in let g = fun z -> ? in positive u|},
  ["any type, 0 ≤ n"; "any type, 0 ≤ n"], ["root u"; "0"], "∀n. Integer n → Bool";
  {|let f = fun u -> let y = ? in (positive u, ?)|},
  ["any type, 0 ≤ n"; "any type, 0 ≤ n"], ["root u"; "0"], "∀n. Integer n → (Bool, Integer 0)";
  {|let f = fun u -> (fun x -> let g = fun z -> ? in positive u) ?|},
  ["any type, 0 ≤ n"; "any type, 0 ≤ n"], ["root u"; "0"], "∀n[0 ≤ n]. Integer n → Bool";
  {|let f = fun u -> (fun x -> (fun z -> let b = z in positive u) ?) ?|},
  ["any type, 0 ≤ n"; "any type, 0 ≤ n"], ["0"; "0"], "∀n[0 ≤ n]. Integer n → Bool";
  {|let f = fun u -> (fun x -> let _ = positive u in let b = ? in 0) ?|},
  ["any type"; "any type, 0 ≤ n"], ["root u"; "0"], "∀n[0 ≤ n]. Integer n → Integer 0";
  {|let f = fun u -> (fun x -> let b = (?, 0) in positive u) ?|},
  ["any type, 0 ≤ n"; "any type, 0 ≤ n"], ["root u"; "0"], "∀n[0 ≤ n]. Integer n → Bool";
  {|let f = fun u -> (fun x y -> ?) ? (positive u)|},
  ["any type, 0 ≤ n"; "any type, 0 ≤ n"], ["0"; "0"], "∀n[0 ≤ n]. Integer n → Integer 0";
  {|let f = fun u -> (fun x -> let b = positive ? in positive u) ?|},
  ["Integer k, 0 ≤ n, 0 ≤ k"; "any type, 0 ≤ n"], ["0"; "0"], "∀n[0 ≤ n]. Integer n → Bool";
  (* The binder of a [let] has the contents of a package. *)
  {|let f = fun u -> let a = ? in let b = ? in let c = a in positive u|},
  ["any type, " ^ leaves_out; "any type, 0 ≤ n"], ["root u"; "0"], "∀n. Integer n → Bool";
  (* What an arm that only compares indices uses as an integer is not a package. *)
  {|let f = fun u v -> (fun x -> let g = fun z -> ? in let _ = (match u with y when u <= 10 -> (let _ = g 0 + 1 in True) | _ -> True) in let b = g 0 in positive v) ?|},
  ["unavailable: hole requirement depends on an unresolved branch"; "any type, 0 ≤ n"],
  ["0"; "0"], "∀k, n[0 ≤ n]. Integer k → Integer n → Bool";
  (* A guard says nothing of what the program asks of its inputs. *)
  {|let f = fun u -> let y = ? in let _ = (if ? then True else True) in positive u|},
  ["any type, 0 ≤ n"; "any type"], ["root u"; "u <= 3"], "∀n. Integer n → Bool";
  {|let f = fun u -> let y = ? in let _ = (match ? with True -> True | False -> True) in positive u|},
  ["any type, 0 ≤ n"; "Bool, 0 ≤ n"], ["root u"; "True"], "∀n. Integer n → Bool";
]

(* Fillings that ask for the opposite of a requirement which stays. *)
let refused_together = [
  {|let f = fun u -> (fun x -> let g = fun z -> ? in positive u) ?|},
  [["(let _ = positive (neg u + -1) in 0)"; "0"]; ["0"; "(let _ = positive (neg u + -1) in 0)"]];
  {|let f = fun u -> let a = ? in let b = ? in positive u|},
  [["0"; "(let _ = positive (neg u + -1) in 0)"]];
  {|let f = fun u -> (fun x -> let _ = positive x in let b = ? in below 3 x) ?|},
  [["root (x + -3)"; "minus"]];
  {|let f = fun u -> (fun x -> let _ = Two (x, 0) in let b = ? in let _ = Two (x, 0) in 0) ?|},
  [["root minus"; "four"]];
  {|let f = fun u -> (fun x -> let _ = positive x in let b = ? in let _ = Two (x, u) in 0) ?|},
  [["root minus"; "minus"]];
  {|let f = fun u -> let rec h = ? in let _ = Two (h, u) in let _ = Two (h, 0) in assert num h <= u; let m = ? in True|},
  [["four"; "root minus"]];
  {|let f = fun u -> (fun x -> let k = ? in let c = k in let m = fun y -> (let r = c True in True) in let _ = Two (x, 0) in 0) ?|},
  [["(fun _ -> root minus)"; "four"]];
  {|let f = fun u -> (fun x -> let rec use = fun z -> (let r = z True in True) in let k = ? in let m = fun y -> use k in let _ = Two (x, 0) in 0) ?|},
  [["(fun _ -> root minus)"; "four"]];
]

let fill_each source fillings =
  match String.split_on_char '?' source with
  | [] -> source
  | first :: rest ->
    List.fold_left2 (fun program filling rest -> program ^ filling ^ rest) first fillings rest

let raw_reports_of source =
  let found = ref [] in
  infer ~on_holes:(fun rs -> found := !found @ rs) source;
  !found

let reports_of source = List.map show_report (raw_reports_of source)

(* Both notes stand in the text and in the JSON. *)
let check_both_notes () =
  let source = package_functions ^
    "let f = fun u -> (fun x -> let b = ? in let m = function y when x <= 1 -> True | _ -> False in positive x) ?" in
  let r = List.nth (raw_reports_of source) 1 and notes = decides_arm ^ "; " ^ leaves_out in
  List.iter (fun (shown, text) -> assert_bool text (Aux.contains text shown))
    ["note: " ^ notes, Format.asprintf "%a" (Holes.pr_report ?source:None) r;
     sp "\"incomplete\": \"%s\"" notes, Holes.json_report r]

let check_filled_type (source, reports, fillings, ty) =
  let found = reports_of (package_functions ^ source) in
  assert_equal ~msg:source ~printer:(String.concat "; ") reports found;
  let filled = fill_each source fillings in
  let types, _ = infer_types (package_functions ^ filled) in
  assert_equal ~msg:filled ~printer:Fun.id ty
    (Holes.one_line Terms.pr_typscheme (List.assoc "f" types))

(* What a report shows of the variables bound in the definition, the facts that
   hold at the hole, and what it says of the hole. *)
let show_with_scope r =
  String.concat ", " (List.filter_map (fun b ->
      if b.Holes.local then
        Some (sp "%s : %s" b.Holes.name (Holes.one_line Terms.pr_typscheme b.scheme))
      else None) r.Holes.bindings) ^ "; "
  ^ (if r.Holes.given = [] then "" else
       sp "given %s; " (String.concat " ∧ " (Holes.atoms_str r.Holes.given)))
  ^ show_report r

let inference_picks = {|(match w with TBool -> (match u with y when u <= 9 -> below u 3 | _ -> True) | TInt -> (match u with y when u <= 9 -> positive u | _ -> True))|}

let same_effect = {|lattice IO, Exn
datatype Eff : lattice
datacons DoIO : Eff IO
external let same_effect : ∀e. Eff e → Eff e → Bool = "fun _ _ -> true"
|}

(* Reports on programs where inference picks an index of a variable in scope,
   because nothing else fixes it (#1490). The report shows a variable in its
   place. Each program comes with a filling that fits and the type that inference
   gives [f] with it. *)
let picked_indices = [
  sp "let f = fun u w -> (fun x -> %s) ?" inference_picks,
  "u : Integer n, w : Tag a; any type, a = Bool ∧ n ≤ 9 ⟹ n ≤ 3, a = Int ∧ n ≤ 9 ⟹ 0 ≤ n",
  "(let _ = positive (u + -1) in 0)", "∀n, a[n ≤ 3 ∧ 1 ≤ n]. Integer n → Tag a → Bool";
  (* The bound of [v] names the index of [u], and not the number. *)
  sp "let f = fun u v w -> (fun x -> let _ = below u v in %s) ?" inference_picks,
  "u : Integer k, v : Integer n, w : Tag a; any type, k ≤ n, a = Bool ∧ k ≤ 9 ⟹ k ≤ 3, a = Int ∧ k ≤ 9 ⟹ 0 ≤ k",
  "(let _ = positive (u + -1) in 0)",
  "∀k, n, a[k ≤ 3 ∧ k ≤ n ∧ 1 ≤ k]. Integer k → Integer n → Tag a → Bool";
  (* The index of [y] goes with that of [u]. *)
  sp "let f = fun u w -> let y = u + 1 in let _ = %s in ?" inference_picks,
  "u : Integer n, w : Tag b, y : Integer (n + 1); any type, b = Bool ∧ n ≤ 9 ⟹ n ≤ 3, b = Int ∧ n ≤ 9 ⟹ 0 ≤ n",
  "(let _ = positive (u + -1) in 0)", "∀n, a[n ≤ 3 ∧ 1 ≤ n]. Integer n → Tag a → Integer 0";
  (* Inference gives [u] and [v] one index, which is no fact either. *)
  {|let f = fun u v w -> (fun x -> (match w with TBool -> below u v | TInt -> below v u)) ?|},
  "u : Integer n, v : Integer k, w : Tag a; any type, a = Bool ⟹ n ≤ k, a = Int ⟹ k ≤ n",
  "(let _ = below v 7 in 0)", "∀n, a[n ≤ 7]. Integer n → Integer n → Tag a → Bool";
  (* The recursive call has the number in the type that inference gave [f]. *)
  sp "let rec f = fun u w -> (fun x -> let _ = f u w in %s) ?" inference_picks,
  "u : Integer n, w : Tag a; any type, a = Bool ∧ n ≤ 9 ⟹ n ≤ 3, a = Int ∧ n ≤ 9 ⟹ 0 ≤ n, "
  ^ leaves_out,
  "(let _ = positive (u + -1) in 0)", "∀n, a[n ≤ 3 ∧ 1 ≤ n]. Integer n → Tag a → Bool";
  (* The same for the type of a local definition around the hole, and before it. *)
  sp "let f = fun z w -> let rec g = fun u -> (fun x -> %s) ? in 0" inference_picks,
  "z : a, w : Tag b, g : ∀k. Integer k → Bool, u : Integer n; any type, b = Bool ∧ n ≤ 9 ⟹ n ≤ 3, b = Int ∧ n ≤ 9 ⟹ 0 ≤ n, "
  ^ leaves_out,
  "(let _ = positive (u + -1) in 0)", "∀a, b. a → Tag b → Integer 0";
  sp "let f = fun z w -> let rec g = fun u -> %s in ?" inference_picks,
  "z : a, w : Tag c, g : ∀n. Integer n → Bool; any type, " ^ leaves_out,
  "(let _ = g 1 in 0)", "∀a, b. a → Tag b → Integer 0";
  (* The arms ask it of a local name, or of what a package gives. *)
  {|let f = fun u w -> let c = neg u in (fun x -> (match w with TBool -> positive c | TInt -> positive u)) ?|},
  "u : Integer n, w : Tag a, c : Integer (-n); any type, a = Bool ⟹ 0 ≤ -n, a = Int ⟹ 0 ≤ n",
  "0", "∀a. Integer 0 → Tag a → Bool";
  {|external let pk : ∀n. Integer n → ∃k[0 ≤ k]. (Integer n, Integer k) = "fun x -> x, 0"
let f = fun u w -> let (c, _) = pk u in (fun x -> (match w with TBool -> positive c | TInt -> positive (neg u))) ?|},
  "u : Integer k, w : Tag a, c : Integer n; given n = k; any type, a = Bool ⟹ 0 ≤ k, a = Int ⟹ 0 ≤ -k",
  "0", "∀a. Integer 0 → Tag a → Bool";
  (* An arm that says nothing of [u] leaves its index open. *)
  {|let f = fun u w -> (fun x -> match w with TBool -> (let _ = Two (u, 0) in 0) | _ -> 0) ?|},
  "u : Integer n, w : Tag a; any type, a = Bool ⟹ n = 0", "0",
  "∀a. Integer 0 → Tag a → Integer 0";
  {|let f = fun u b -> (fun x -> match b with y when b <= 9 -> let _ = Two (u, 0) in True | _ -> True) ?|},
  "u : Integer k, b : Integer n; any type, n ≤ 9 ⟹ k = 0", "0",
  "∀n. Integer 0 → Integer n → Bool";
  (* Two constructors of one type, where the second says nothing of [u]. *)
  {|let f = fun u v -> (fun x -> match signed v with Natural k -> (let _ = Two (u, 0) in True) | Negative -> True) ?|},
  "u : Integer k, v : Integer n; any type, 0 ≤ n ⟹ k = 0", "0",
  "∀n. Integer 0 → Integer n → Bool";
  {|let f = fun u v -> match signed v with Natural k -> (let _ = Two (u, 0) in True) | Negative -> ?|},
  "u : Integer k, v : Integer n; given n ≤ -1; Bool", "True",
  "∀n. Integer 0 → Integer n → Bool";
  (* The other arm is the hole, which asks nothing of [u]. *)
  {|let f = fun u v w -> match w with TBool -> (let _ = Two (u, 0) in v) | _ -> ?|},
  "u : Integer n, v : a, w : Tag b; a, b = Bool ⟹ n = 0", "v",
  "∀a, b. Integer 0 → a → Tag b → a";
  (* The index is inside a type with a type variable, or a sum has it. *)
  {|external let check : ∀a. (a, Integer 0) → Bool = "fun _ -> true"
let f = fun u b -> (fun x -> match b with y when b <= 9 -> check u | _ -> True) ?|},
  "u : (a, Integer k), b : Integer n; any type, n ≤ 9 ⟹ k = 0", "0",
  "∀n, a. (a, Integer 0) → Integer n → Bool";
  {|let f = fun u v b -> (fun x -> let _ = Two (u + 1, v) in match b with y when b <= 9 -> (let _ = Two (u, 0) in True) | _ -> True) ?|},
  "u : Integer k, v : Integer (k + 1), b : Integer n; any type, n ≤ 9 ⟹ k = 0", "0",
  "∀n. Integer 0 → Integer 1 → Integer n → Bool";
  (* A guard fixes [b] around the hole, and nothing fixes [u]. *)
  {|let f = fun u b k -> match b with y when b <= 3 && 3 <= b -> (fun x -> match k with y when k <= 9 -> (let _ = Two (u, b) in 0) | _ -> 0) ? | _ -> 0|},
  "u : Integer i, b : Integer k, k : Integer n, y : Integer k; given 3 ≤ k ∧ k ≤ 3; any type, n ≤ 9 ⟹ i = k",
  "0", "∀k, n. Integer k → Integer k → Integer n → Integer 0";
  (* An order and a lattice. *)
  order ^ {|let f = fun u b -> (fun x -> match b with y when b <= 9 -> same_level u LLo | _ -> True) ?|},
  "u : Level o, b : Integer n; any type, n ≤ 9 ⟹ o = Lo", "0",
  "∀n. Level Lo → Integer n → Bool";
  same_effect ^ {|let f = fun u b -> (fun x -> match b with y when b <= 9 -> same_effect u DoIO | _ -> True) ?|},
  "u : Eff e, b : Integer n; any type, n ≤ 9 ⟹ e = IO", "0",
  "∀n. Eff IO → Integer n → Bool";
]

(* An index that the program fixes keeps its value. *)
let fixed_indices = [
  {|let f = fun v -> let u = 0 in (fun x -> x) ?|}, "v : a, u : Integer 0; any type";
  {|let f = fun u -> (fun x -> let _ = Two (u, 0) in True) ?|}, "u : Integer 0; any type";
  {|let f = fun u -> (fun x -> let _ = positive u in below u zero) ?|}, "u : Integer 0; any type";
  sp "let f = fun u w -> (fun x -> let _ = Two (u, 0) in %s) ?" inference_picks,
  "u : Integer 0, w : Tag a; any type";
  sp "let f = fun u v w -> let _ = Two (u, v) in (fun x -> %s) ?" inference_picks,
  "u : Integer n, v : Integer n, w : Tag a; any type, a = Bool ∧ n ≤ 9 ⟹ n ≤ 3, a = Int ∧ n ≤ 9 ⟹ 0 ≤ n";
  (* All the arms of a match say it, also where a guard comes first, and where
     one match is inside another. *)
  {|let f = fun u -> let m = fun s -> (match s with TBool -> 0 | TInt -> 0) in ?|},
  "u : a, m : Tag c → Integer 0; any type";
  {|let f = fun u w -> let y = (match w with TBool -> u | TInt -> u) in (fun x -> let _ = u + 1 in x) ?|},
  "u : Integer n, w : Tag b, y : Integer n; any type";
  {|let f = fun u w -> (fun x -> match w with TBool -> (let _ = Two (u, 0) in 0) | s -> (let _ = Two (u, 0) in 0)) ?|},
  "u : Integer 0, w : Tag a; any type";
  {|let f = fun u b w -> let y = (match w with TBool when b <= 3 -> 0 | TBool -> 0 | TInt -> 0) in (fun x -> x) ?|},
  "u : a, b : Integer n, w : Tag c, y : Integer 0; any type";
  {|let f = fun v w -> let y = (match w with TBool -> (match v with TBool -> 0 | TInt -> 0) | TInt -> 0) in (fun x -> x) ?|},
  "v : Tag b, w : Tag c, y : Integer 0; any type";
  (* The type of [g] fixes what its recursive call gives, and so does that of [f]. *)
  {|let f = fun u -> let rec g = fun k -> let b = (g True) in let _ = positive b in (match u with True -> ? | False -> 0) in let _ = g True in 0|},
  "u : Bool, g : ∀c. c → Integer 0, k : a, b : Integer 0; given 0 ≤ 0; Integer 0";
  {|let rec f = fun u -> let b = (f True) in let rec a = b in assert num a <= 3; (match u with True -> ? | False -> 0)|},
  "u : Bool, b : Integer 0, a : Integer 0; Integer 0";
  order ^ {|let f = fun u -> (fun x -> same_level u LHi) ?|}, "u : Level Hi; any type";
  order ^ {|let f = fun u b -> (fun x -> match b with True -> same_level u LLo | False -> same_level u LLo) ?|},
  "u : Level Lo, b : Bool; any type";
  same_effect ^ {|let f = fun u -> (fun x -> same_effect u DoIO) ?|}, "u : Eff IO; any type";
  order ^ {|let f = fun v -> let u = LLo in (fun x -> x) ?|}, "v : a, u : Level Lo; any type";
  same_effect ^ {|let f = fun v -> let u = DoIO in (fun x -> x) ?|}, "v : a, u : Eff IO; any type";
  (* A guard or a pattern around the hole fixes it, and the facts there say so. A
     use of [u] below adds nothing. *)
  {|let f = fun u -> match u with y when u <= 0 && 0 <= u -> (fun x -> 0) ? | _ -> 0|},
  "u : Integer n, y : Integer n; given 0 ≤ n ∧ n ≤ 0; any type";
  {|let f = fun u b -> match u with y when u <= 0 && 0 <= u -> (fun x -> match b with z when b <= 9 -> (let _ = Two (u, 0) in 0) | _ -> 0) ? | _ -> 0|},
  "u : Integer k, b : Integer n, y : Integer k; given 0 ≤ k ∧ k ≤ 0; any type";
  order ^ {|let f = fun u b -> match u with LLo -> (fun x -> match b with y when b <= 9 -> same_level u LLo | _ -> True) ? | LHi -> True|},
  "u : Level o, b : Integer n; given p = o ∧ Lo = p; any type";
  same_effect ^ {|let f = fun u b -> match u with DoIO -> (fun x -> match b with y when b <= 9 -> same_effect u DoIO | _ -> True) ?|},
  "u : Eff e, b : Integer n; given f = e ∧ IO = f; any type";
  (* One match needs what another gives, in the constraint or in an arm. *)
  {|let f = fun w v -> let y = (match w with TBool -> 0 | TInt -> 0) in let z = (match v with TBool -> y | TInt -> y) in (fun x -> x) ?|},
  "w : Tag b, v : Tag c, y : Integer 0, z : Integer 0; any type";
  {|let f = fun w v -> let z = (match v with TBool -> (let y = (match w with TBool -> 0 | TInt -> 0) in match w with TBool -> y | TInt -> y + 0) | TInt -> 0) in (fun x -> x) ?|},
  "w : Tag b, v : Tag c, z : Integer 0; any type";
  {|let f = fun u w v -> let y = (match w with TBool -> u + 1 | TInt -> 1 + u) in let z = (match v with TBool -> y | TInt -> u + 1) in (fun x -> x) ?|},
  "u : Integer n, w : Tag b, v : Tag c, y : Integer (n + 1), z : Integer (n + 1); any type";
  {|let f = fun u w -> let y = (match w with TBool -> 2 * u | TInt -> u + u) in (fun x -> x) ?|},
  "u : Integer n, w : Tag b, y : Integer (2 n); any type";
]

(* The reports of both holes, each read beside the other. *)
let picked_beside_a_hole = [
  (* The other hole is an arm, which asks nothing of [u]. *)
  {|let f = fun u v w -> (fun x -> match w with TBool -> (let _ = Two (u, 0) in v) | _ -> ?) ?|},
  ["u : Integer n, v : a, w : Tag b, x : c; a, b = Bool ⟹ n = 0";
   "u : Integer n, v : a, w : Tag b; any type, b = Bool ⟹ n = 0"];
  (* The filling [same u 0] of the first hole leaves nothing to ask of [u]. *)
  {|external let same : ∀n, k. Integer n → Integer k → ∃i[n = k]. Integer i = "fun x _ -> x"
let f = fun u -> (fun x -> let b = ? in let _ = Two (u, 0) in 0) ?|},
  ["u : Integer 0, x : a; any type"; "u : Integer n; any type, " ^ leaves_out];
  (* A filling frees the index of [u] together with those of the goal (#1527). *)
  {|let f = fun u -> (fun x -> let k = efunction y -> (x, 0) in let _ = Two (x, (u, u)) in let b = ? in let _ = Two (x, (0, 0)) in True) ?|},
  ["u : Integer 0, x : (Integer 0, Integer 0), k : a → ∃.((Integer 0, Integer 0), Integer 0); any type";
   "u : Integer n; (Integer n, Integer n), " ^ leaves_out];
  (* So does the type of a local function that captures [u]. *)
  {|let f = fun u -> let rec g = fun z -> u in (fun x -> let k = efunction y -> (x, 0) in let _ = Two (x, (u, u)) in let b = ? in let _ = Two (x, (0, 0)) in True) ?|},
  ["u : Integer 0, g : ∀c. c → Integer 0, x : (Integer 0, Integer 0), k : a → ∃.((Integer 0, Integer 0), Integer 0); any type";
   "u : Integer n, g : ∀a. a → Integer n; (Integer n, Integer n), " ^ leaves_out];
  {|let f = fun u -> let rec g = fun z -> z + u in (fun x -> let k = efunction y -> (x, 0) in let _ = Two (x, (u, u)) in let b = ? in let _ = Two (x, (0, 0)) in True) ?|},
  ["u : Integer 0, g : ∀n. Integer n → Integer n, x : (Integer 0, Integer 0), k : a → ∃.((Integer 0, Integer 0), Integer 0); any type";
   "u : Integer k, g : ∀n. Integer n → Integer (n + i); (Integer k, Integer k), " ^ leaves_out];
  (* The bound of [g] is on [z + u], so [0 ≤ n] goes with the index of [u]. *)
  {|let f = fun u -> let rec g = fun z -> (let _ = positive (z + u) in z) in (fun x -> let k = efunction y -> (x, 0) in let _ = Two (x, (u, u)) in let b = ? in let _ = Two (x, (0, 0)) in True) ?|},
  ["u : Integer 0, g : ∀n[0 ≤ n]. Integer n → Integer n, x : (Integer 0, Integer 0), k : a → ∃.((Integer 0, Integer 0), Integer 0); any type";
   "u : Integer k, g : ∀n. Integer n → Integer n; (Integer k, Integer k), " ^ leaves_out];
  (* Without a reading of the types, every index is open, and a package is a type. *)
  {|let f = fun u -> let rec g = efunction z -> u in let rec i = fun z -> z + u in (fun x -> let _ = Two (x, (u, u)) in let b = ? in let _ = Two (x, (0, 0)) in True) ?|},
  ["u : Integer 0, g : ∀b. b → ∃.Integer 0, i : ∀n. Integer n → Integer n, x : (Integer 0, Integer 0); any type";
   "u : Integer k, g : ∀a. a → b, i : Integer n → Integer i; (Integer j, Integer m), " ^ leaves_out];
  {|let f = fun u -> let rec g = efunction z -> u in let rec i : ∀n[0 ≤ n]. Integer n → Integer n = fun z -> z in (fun x -> let _ = Two (x, (u, u)) in let b = ? in let _ = Two (x, (0, 0)) in True) ?|},
  ["u : Integer 0, g : ∀b. b → ∃.Integer 0, i : ∀n[0 ≤ n]. Integer n → Integer n, x : (Integer 0, Integer 0); any type";
   "u : Integer k, g : ∀a. a → b, i : ∀n[0 ≤ n]. Integer n → Integer n; (Integer i, Integer j), " ^ leaves_out];
  (* Only the uses of [h] say that its type is an integer's. *)
  package_functions ^ {|let f = fun b -> let rec h = ? in let other = ? in match b with Packed u -> let _ = Two (h, 0) in assert num h + 1 <= 3; True|},
  ["b : Pack, h : ∀a. a; Integer n, " ^ leaves_out; "b : Pack, h : ∀c. c; any type"];
]

let same_constructors =
  "types that a conditional requirement equates at one index have the same constructors at all"

(* The notes of every report with a condition that equates types. *)
let type_notes = same_constructors ^ "; " ^ decides_arm

let take = {|external let take : ∀a. Tag a → a → a = "fun _ y -> y"
|}

let products = {|datacons Other : Gate 2
datatype Product : int
datacons Same : ∀n. Gate n ⟶ Product n
datacons Square : ∀n. Gate n ⟶ Product (n * n)
|}

let effects = {|lattice IO, Exn
lattice Net
datatype Eff : lattice
datacons DoIO : Eff IO
datacons DoExn : Eff Exn
datacons DoNet : Eff Net
datacons Seq : ∀e, f. Eff e * Eff f ⟶ Eff (e ⊔ f)
|}

let lists = {|datatype List : type * num
datacons LNil : ∀a. List (a, 0)
datacons LCons : ∀a, n[0 ≤ n]. a * List (a, n) ⟶ List (a, n + 1)
|}

let key = {|datatype Key : type * int
datacons Need : Key (Gate 0, 0)
datacons Skip : Key (Gate 1, 0)
datacons Also : Key (Gate 0, 1)
external let same : ∀a, n. Key (a, n) → a → a = "fun _ y -> y"
|}

let calls = {|datacons Other : Gate 2
external let mk : ∀n. Gate n → Gate (n + 1) = "fun x -> x"
external let next : ∀n, k[k = n + 1]. Gate n → Gate k = "fun x -> x"
|}

(* Reports on programs where inference gives the hole and a variable in scope, or
   two such variables, one type that only some arms need (#1524). The report keeps
   the types apart and states what each arm asks, with the {!type_notes}. Each program
   comes with a filling that fits only so, the type that inference gives [f] with it,
   and fillings that do not fit, with how inference refuses them. Where it gives up, a
   filling may fit. With the hole in an arm it can do so on all that do not. *)
let arm_types = [
  {|let f = fun v g -> (fun x -> (match g with Zero -> let _ = Two (x, v) in 0 | One -> 0)) ?|},
  "v : a, g : Gate n; b, 0 = n ⟹ b = a",
  "g", "∀n. Gate 0 → Gate n → Integer 0",
  ["(Two (v, v))", Mismatch];
  {|let f = fun u v g -> (fun x -> (match g with Zero -> let _ = Two (x, v) in (match u with TBool -> (let _ = (fun z -> z) x in 0)) | One -> 0)) ?|},
  "u : Tag b, v : a, g : Gate n; c, 0 = n ⟹ c = a",
  "g", "∀n, a. Tag a → Gate 0 → Gate n → Integer 0",
  ["(Two (v, v))", Mismatch];
  (* The type is a part of the goal, or the two arms ask for different types. *)
  {|let f = fun v g -> (fun x -> (match g with Zero -> let _ = Two (x, (v, True)) in 0 | One -> 0)) ?|},
  "v : a, g : Gate n; (b, Bool), 0 = n ⟹ b = a",
  "(g, True)", "∀n. Gate 0 → Gate n → Integer 0",
  ["(Two (v, v), True)", Mismatch];
  {|let f = fun v w g -> (fun x -> (match g with Zero -> let _ = Two (x, v) in 0 | One -> let _ = Two (x, w) in 0)) ?|},
  "v : a, w : b, g : Gate n; c, 0 = n ⟹ c = a, 1 = n ⟹ c = b",
  "g", "∀n. Gate 0 → Gate 1 → Gate n → Integer 0",
  ["(Two (v, v))", Mismatch];
  (* Another match is inside the arm. *)
  {|let f = fun v h g -> (fun x -> (match g with Zero -> (match h with Zero -> let _ = Two (x, v) in 0 | One -> 0) | One -> 0)) ?|},
  "v : a, h : Gate k, g : Gate n; b, 0 = n ∧ 0 = k ⟹ b = a",
  "g", "∀k, n. Gate 0 → Gate k → Gate n → Integer 0",
  ["(Two (v, v))", Mismatch];
  {|let f = fun u v g -> (fun x -> (match g with Zero -> (match u with TBool -> let _ = Two (x, v) in 0 | TInt -> let _ = Two (x, v) in 0) | One -> 0)) ?|},
  "u : Tag b, v : a, g : Gate n; c, b = Bool ∧ 0 = n ⟹ c = a, b = Int ∧ 0 = n ⟹ c = a",
  "g", "∀n, a. Tag a → Gate 0 → Gate n → Integer 0",
  ["(Two (v, v))", Mismatch];
  (* The arm is inside one that fixes a type. Only there does [g] have its type, in
     the second program. *)
  {|let f = fun u v w g -> let _ = (match g with Zero -> 0 | One -> 0) in (fun x -> (match u with TBool -> 0 | TInt -> (match g with Zero -> 0 | One -> (let _ = Two (w, v) in 0)))) ?|},
  "u : Tag b, v : a, w : r, g : Gate n; any type, b = Int ∧ 1 = n ⟹ a = r",
  "(let _ = Two (v, g) in Two (w, One))", "∀n, a. Tag a → Gate n → Gate 1 → Gate n → Integer 0",
  ["(let _ = Two (w, Two (v, v)) in 0)", Mismatch];
  {|let f = fun u v w g -> (fun x -> (match u with TBool -> 0 | TInt -> (match g with Zero -> 0 | One -> (let _ = Two (w, v) in 0)))) ?|},
  "u : Tag b, v : a, w : r, g : Gate n; any type, b = Int ∧ 1 = n ⟹ a = r",
  "(let _ = Two (v, g) in Two (w, One))", "∀n, a. Tag a → Gate n → Gate 1 → Gate n → Integer 0",
  ["(let _ = Two (w, Two (v, v)) in 0)", Mismatch];
  (* The hole is an arm, and the other arm gives the result its type. *)
  {|let f = fun g v -> match g with Zero -> ? | One -> v|},
  "g : Gate n, v : a; given 0 = n; b, 1 = n ⟹ b = a",
  "g", "∀n. Gate n → Gate 0 → Gate 0",
  ["(let _ = Two (v, One) in let _ = Two (g, One) in Zero)", Out_of_range];
  {|let f = fun u v -> if u <= 3 then ? else v|},
  "u : Integer n, v : a; given n ≤ 3; b, 4 ≤ n ⟹ b = a",
  "u", "∀n. Integer n → Integer n → Integer n",
  ["(let _ = Two (v, 0) in u)", Out_of_range];
  (* Bounds can fix an index too. *)
  {|let f = fun u v -> (fun x -> match u with y when u <= 3 && 3 <= u -> let _ = Two (x, v) in 0 | _ -> 0) ?|},
  "u : Integer n, v : a; b, 3 ≤ n ∧ n ≤ 3 ⟹ b = a",
  "u", "∀n. Integer n → Integer n → Integer 0",
  ["(Two (v, v))", Mismatch];
  {|let f = fun u v -> (fun x -> match u with y when u <= 3 && 3 <= u -> let _ = Two (x, v) in 0) ?|},
  "u : Integer n, v : a; b, 3 ≤ n ∧ n ≤ 3 ⟹ b = a",
  "u", "∀n. Integer n → Integer n → Integer 0",
  ["(Two (v, v))", Mismatch];
  (* An order and a lattice. *)
  order ^ {|let f = fun v g -> (fun x -> (match g with LLo -> let _ = Two (x, v) in 0 | LHi -> 0)) ?|},
  "v : a, g : Level o; b, Lo = o ⟹ b = a",
  "g", "∀o. Level o → Level o → Integer 0",
  ["(Two (v, v))", Mismatch];
  {|lattice IO, Exn
datatype Eff : lattice
datacons DoIO : Eff IO
datacons DoExn : Eff Exn
let f = fun v g -> (fun x -> (match g with DoIO -> let _ = Two (x, v) in 0 | DoExn -> 0)) ?|},
  "v : a, g : Eff e; b, IO = e ⟹ b = a",
  "g", "∀e. Eff IO → Eff e → Integer 0",
  ["(Two (v, v))", Mismatch];
  (* The match is in a function that the program calls, or beside a recursive call. *)
  {|let f = fun v g -> let m = fun s x -> (match s with Zero -> let _ = Two (x, v) in 0 | One -> 0) in m g ?|},
  "v : a, g : Gate n, m : Gate n → b → Integer 0; b, 0 = n ⟹ b = a",
  "(let _ = Two (v, Zero) in g)", "∀n. Gate 0 → Gate n → Integer 0",
  ["(let _ = Two (v, One) in Zero)", Out_of_range];
  {|let rec f = fun v g -> let _ = f v g in (fun x -> (match g with Zero -> let _ = Two (x, v) in 0 | One -> 0)) ?|},
  "v : c, g : Gate n; b, 0 = n ⟹ b = c",
  "g", "∀n. Gate 0 → Gate n → Integer 0",
  ["(Two (v, v))", Mismatch];
  (* The two types are those of variables in scope. *)
  {|let f = fun v w g -> let _ = (match g with Zero -> let _ = Two (w, v) in 0 | One -> 0) in ?|},
  "v : a, w : c, g : Gate n; any type, 0 = n ⟹ a = c",
  "(let _ = Two (v, g) in Two (w, Zero))", "∀n. Gate n → Gate 0 → Gate n → Two (Gate 0)",
  ["(let _ = Two (v, Zero) in Two (w, One))", Out_of_range];
  (* The arms give [h] a type, which links those of [v] and [w]. For any gates [v] and
     [w] it has an index, and inference decides about no other types. *)
  {|let f = fun v w g -> let y = ? in let h = (match g with Zero -> v | One -> w) in h|},
  "v : a, w : c, g : Gate n; any type, 0 = n ⟹ a = r, 1 = n ⟹ c = r",
  "(let _ = Two (v, Zero) in Two (w, One))", "∀n. Gate 0 → Gate 1 → Gate n → Gate n",
  [];
  take ^ {|let f = fun u v w g -> let _ = take u in match g with Zero -> (match u with TBool -> w | TInt -> v) | One -> ?|},
  "u : Tag b, v : a, w : c, g : Gate n; given 1 = n; r, b = Bool ∧ 0 = n ⟹ r = c, b = Int ∧ 0 = n ⟹ r = a",
  "(let _ = Two (v, Zero) in g)", "∀n, a. Tag a → Gate 0 → Gate n → Gate n → Gate n",
  ["(let _ = Two (v, Zero) in let _ = Two (g, Zero) in One)", Out_of_range];
  (* The filling has the type of [u] only where an arm asks for it. *)
  take ^ {|let f = fun u v w g -> (fun x -> match g with Zero -> (match u with TBool -> let _ = Two (x, v) in 0 | TInt -> let _ = Two (x, w) in 0) | One -> 0) ?|},
  "u : Tag b, v : a, w : c, g : Gate n; r, b = Bool ∧ 0 = n ⟹ r = a, b = Int ∧ 0 = n ⟹ r = c",
  "(let _ = Two (v, True) in take u w)", "∀n, a. Tag a → Bool → a → Gate n → Integer 0",
  ["(let _ = Two (v, 0) in take u w)", Mismatch];
  take ^ {|let f = fun u v w g -> let _ = (match g with Zero -> (match u with TBool -> let _ = Two (w, v) in 0) | One -> (match u with TBool -> let _ = Two (w, v) in 0)) in ?|},
  "u : Tag c, v : a, w : r, g : Gate n; any type, c = Bool ∧ 0 = n ⟹ a = r, c = Bool ∧ 1 = n ⟹ a = r",
  "(let _ = Two (v, True) in take u w)", "∀n, a. Tag a → Bool → a → Gate n → a",
  ["(let _ = Two (v, 0) in take u w)", Mismatch];
  (* All arms need the type, but each only for [u = 3], or only where the indices of
     [g] and [h] are equal. *)
  {|let f = fun u v g -> (fun x -> match g with Zero when u <= 3 && 3 <= u -> let _ = Two (x, v) in 0 | One when u <= 3 && 3 <= u -> let _ = Two (x, v) in 0) ?|},
  "u : Integer k, v : a, g : Gate n; b, 0 = n ∧ 3 ≤ k ∧ k ≤ 3 ⟹ b = a, 1 = n ∧ 3 ≤ k ∧ k ≤ 3 ⟹ b = a",
  "(let _ = Two (v, 3) in u)", "∀k, n. Integer k → Integer 3 → Gate n → Integer 0",
  ["(let _ = Two (v, 2) in u)", Out_of_range];
  {|let f = fun v g h -> (fun x -> match (g, h) with (Zero, Zero) -> let _ = Two (x, v) in 0 | (One, One) -> let _ = Two (x, v) in 0) ?|},
  "v : a, g : Gate k, h : Gate n; b, 0 = k ∧ 0 = n ⟹ b = a, 1 = k ∧ 1 = n ⟹ b = a",
  "(let _ = Two (v, h) in g)", "∀k, n. Gate n → Gate k → Gate n → Integer 0",
  ["(let _ = Two (v, Zero) in g)", Out_of_range];
  {|let f = fun v w g h -> let _ = (match (g, h) with (Zero, One) -> let _ = Two (v, w) in 0 | (One, Zero) -> 0) in ?|},
  "v : a, w : c, g : Gate k, h : Gate n; any type, 0 = k ∧ 1 = n ⟹ a = c",
  "(let _ = Two (v, Zero) in let _ = Two (w, g) in v)", "∀k, n. Gate 0 → Gate k → Gate k → Gate n → Gate 0",
  ["(let _ = Two (v, Zero) in Two (w, One))", Out_of_range];
  (* Both arms give [h] the type of [v], and one arm links it with that of [w]. *)
  {|let f = fun v w g -> let _ = ? in (fun h -> match g with Zero -> 0 | One -> let _ = Two (h, w) in 0) (match g with Zero -> v | One -> v)|},
  "v : a, w : c, g : Gate n; any type, 1 = n ⟹ a = c",
  "(let _ = Two (v, g) in Two (w, One))", "∀n. Gate n → Gate 1 → Gate n → Integer 0",
  ["(let _ = Two (v, Zero) in Two (w, One))", Out_of_range];
  (* The match has the type of [v], except where one arm gives it that of [w]. *)
  {|let f = fun u v w g -> (fun x -> let _ = Two (x, w) in (match g with Zero -> v | One -> (match u with TBool -> v | TInt -> w))) ?|},
  "u : Tag b, v : a, w : c, g : Gate n; c, 0 = n ⟹ a = r, b = Bool ∧ 1 = n ⟹ a = r, b = Int ∧ 1 = n ⟹ c = r",
  "(let _ = Two (v, One) in let _ = Two (w, g) in g)", "∀n, a. Tag a → Gate 1 → Gate n → Gate n → Gate 1",
  ["(let _ = Two (v, Zero) in let _ = Two (w, g) in g)", Out_of_range];
  (* Some input reaches no arm that needs the type. The indices of a filling need not
     be sums: [n * n], a join and [max (n, 3)] each agree with another index there. *)
  products ^ {|let f = fun v g -> (fun x -> match g with Zero -> let _ = Two (x, v) in 0 | One -> let _ = Two (x, v) in 0 | Other -> 0) ?|},
  "v : a, g : Gate n; b, 0 = n ⟹ b = a, 1 = n ⟹ b = a",
  "(let _ = Two (v, Same g) in Square g)", "∀k, n[n*n = k]. Product n → Gate n → Integer 0",
  ["(Two (v, v))", Mismatch];
  effects ^ {|let f = fun v g -> (fun x -> match g with DoIO -> let _ = Two (x, v) in 0 | DoExn -> let _ = Two (x, v) in 0 | DoNet -> 0) ?|},
  "v : a, g : Eff e; b, IO = e ⟹ b = a, Exn = e ⟹ b = a",
  "(let _ = Two (v, Seq (DoIO, DoExn)) in Seq (g, Seq (DoIO, DoExn)))",
  "∀e. Eff (Exn ⊔ IO) → Eff e → Integer 0",
  ["(Two (v, v))", Mismatch];
  {|datatype Cap : int
datacons Plain : ∀n. Integer n ⟶ Cap n
datacons Most : ∀k, n[k = max (n, 3)]. Integer n ⟶ Cap k
let f = fun v u -> (fun x -> match u with y when u <= 3 -> let _ = Two (x, v) in 0 | _ -> 0) ?|},
  "v : a, u : Integer n; b, n ≤ 3 ⟹ b = a",
  "(let _ = Two (v, Plain 3) in Most u)", "∀n. Cap 3 → Integer n → Integer 0",
  ["(Two (v, v))", Mismatch];
  {|datacons Other : Gate 2
let f = fun v g -> (fun x -> match g with Zero -> let _ = Two (x, v) in 0 | One -> let _ = Two (x, v) in 0) ?|},
  "v : a, g : Gate n; b, 0 = n ⟹ b = a, 1 = n ⟹ b = a",
  "g", "∀n. Gate n → Gate n → Integer 0",
  ["(Two (v, v))", Mismatch];
  (* Only one arm, or one value of [b], has a gate with the index. *)
  {|datatype Wire : int
datacons Gated : ∀n. Gate n ⟶ Wire n
datacons Raw : ∀n. Integer n ⟶ Wire n
let f = fun v w -> (fun x -> match w with Gated g -> (match g with Zero -> let _ = Two (x, v) in 0 | One -> let _ = Two (x, v) in 0) | Raw _ -> 0) ?|},
  "v : a, w : Wire n; b, 0 = n ⟹ b = a, 1 = n ⟹ b = a",
  "w", "∀n. Wire n → Wire n → Integer 0",
  ["(Two (v, v))", Mismatch];
  {|external let gate_of : ∀n. Integer n → Gate n = "fun _ -> assert false"
let f = fun v u b -> (fun x -> if b then (match gate_of u with Zero -> let _ = Two (x, v) in 0 | One -> let _ = Two (x, v) in 0) else 0) ?|},
  "v : a, u : Integer n, b : Bool; c, 0 = n ⟹ c = a, 1 = n ⟹ c = a",
  "u", "∀n. Integer n → Integer n → Bool → Integer 0",
  ["(Two (v, v))", Mismatch];
  {|let f = fun v w g i -> (fun x -> match g with Zero -> let _ = Two (x, v) in 0 | One -> (if i <= 3 then (let _ = Two (x, v) in 0) else (let _ = Two (w, v) in 0))) ?|},
  "v : a, w : b, g : Gate k, i : Integer n; c, 1 = k ∧ n ≤ 3 ⟹ c = a, 1 = k ∧ 4 ≤ n ⟹ a = b, 0 = k ⟹ c = a",
  "(let _ = Two (v, One) in let _ = Two (w, g) in v)", "∀k, n. Gate 1 → Gate k → Gate k → Integer n → Integer 0",
  ["(let _ = Two (v, One) in let _ = Two (w, Zero) in v)", Out_of_range];
  {|let f = fun v w g i -> match g with Zero -> (if i <= 3 then v else (let _ = Two (w, v) in v)) | One -> ?|},
  "v : a, w : b, g : Gate k, i : Integer n; given 1 = k; c, 0 = k ∧ n ≤ 3 ⟹ c = a, 0 = k ∧ 4 ≤ n ⟹ c = a ∧ a = b",
  "(let _ = Two (v, Zero) in g)", "∀k, n. Gate (-k + 1) → Gate (-k + 1) → Gate k → Integer n → Gate 1",
  [];
  lists ^ {|let f = fun v l -> (fun x -> match l with LNil -> let _ = Two (x, v) in 0 | LCons (_, _) -> 0) ?|},
  "v : a, l : List (b, x); c, x = 0 ⟹ c = a",
  "(let _ = Two (v, LNil) in l)", "∀x, a. List (a, 0) → List (a, x) → Integer 0",
  ["(Two (v, v))", Mismatch];
  (* [Skip] meets what [Need] says of the second index, and not what it says of the
     first, which is inside a type. *)
  key ^ {|let f = fun u v w -> let _ = (match u with Need -> let _ = Two (w, v) in 0 | Skip -> 0 | Also -> let _ = Two (w, v) in 0) in ?|},
  "u : Key (c, n), v : a, w : r; any type, c = (Gate 0) ∧ 0 = n ⟹ a = r, c = (Gate 0) ∧ 1 = n ⟹ a = r",
  "(let _ = Two (v, Zero) in same u w)", "∀n, a. Key (a, n) → Gate 0 → a → a",
  ["(let _ = Two (v, One) in let _ = Two (w, Zero) in 0)", Out_of_range];
  (* An arm of a match on the result of a call, inside another arm. The premises say
     what the call makes of the index of [g]. *)
  calls ^ {|let f = fun v w g h -> let _ = (match h with Zero -> (match mk g with One -> let _ = Two (w, v) in 0 | Other -> 0) | One -> 0) in ?|},
  "v : a, w : c, g : Gate k, h : Gate n; any type, 0 = n ∧ 1 = k + 1 ⟹ a = c",
  "(let _ = Two (v, Zero) in let _ = Two (w, g) in 0)", "∀k, n. Gate 0 → Gate k → Gate k → Gate n → Integer 0",
  ["(let _ = Two (v, One) in let _ = Two (w, Zero) in 0)", Out_of_range];
  calls ^ {|let f = fun u v w g -> let _ = (match u with TBool -> (match next g with One -> let _ = Two (w, v) in 0 | Other -> 0) | TInt -> 0) in ?|},
  "u : Tag c, v : a, w : r, g : Gate n; any type, c = Bool ∧ 1 = n + 1 ⟹ a = r",
  "(let _ = Two (v, Zero) in let _ = Two (w, g) in 0)", "∀n, a. Tag a → Gate 0 → Gate n → Gate n → Integer 0",
  ["(let _ = Two (v, One) in let _ = Two (w, Zero) in 0)", Out_of_range];
  calls ^ {|let f = fun v w g h -> match h with Zero -> (match mk g with One -> ? | Other -> (let _ = Two (w, v) in v)) | One -> v|},
  "v : a, w : b, g : Gate k, h : Gate n; given 0 = n ∧ 1 = k + 1; c, 2 = k + 1 ⟹ c = a ∧ a = b, 1 = n ⟹ c = a",
  "(let _ = Two (v, Other) in let _ = Two (w, mk g) in v)",
  "∀k, n. Gate 2 → Gate (n + k + 1) → Gate k → Gate n → Gate 2",
  [];
]

(* Programs where a filling can give a variable in scope an index that no premise
   of the report has. The filling then meets the conditions, and does not fit. The
   notes say why: the first filling of each program gives the hole and [v] types
   with other constructors, and the second has only other indices. Inference gives
   up on the first, and may accept the second where dead code is allowed. *)
let premises_disabled = [
  {|datatype Cap : int
datacons Plain : ∀n. Integer n ⟶ Cap n
let f = fun v u -> (fun x -> match u with y when u <= 3 -> let _ = Two (x, v) in 0 | _ -> 0) ?|},
  "(let _ = Two (u, 4) in Two (v, v))", "(let _ = Two (u, 4) in let _ = Two (v, Plain 3) in Plain 5)";
  {|datacons Other : Gate 2
let f = fun v g -> (fun x -> match g with Zero -> let _ = Two (x, v) in 0 | One -> let _ = Two (x, v) in 0) ?|},
  "(let _ = Two (g, Other) in Two (v, v))", "(let _ = Two (g, Other) in let _ = Two (v, Zero) in One)";
]

let check_premises_disabled (source, other_constructor, other_index) =
  let source = gate ^ source in
  let check notes outcome =
    assert_equal ~msg:source ~printer:(Option.value ~default:"no note") (Some notes)
      (Option.bind (report_of source) (fun r -> r.Holes.incomplete));
    List.iter (fun (filling, outcome) ->
        assert_equal ~msg:(filling ^ " in " ^ source) ~printer:show_outcome outcome
          (fill source filling)) [other_constructor, Gave_up; other_index, outcome] in
  check type_notes Mismatch;
  InvarGenTTest.with_nodeadcode false (fun () -> check same_constructors Accepted)

(* No condition says what the arms need, so there is no report. *)
let withheld_types = [
  (* Only the answer says what index [mk] gives, and the answer is no proof. The second
     report would else be that the arms cover all inputs. *)
  {|datacons Other : Gate 2
let f = fun v w g h -> let mk = fun a -> (match a with Zero -> One | One -> Other) in let _ = (match h with Zero -> (match mk g with One -> let _ = Two (w, v) in 0 | Other -> 0) | One -> 0) in ?|};
  {|datacons Other : Gate 2
let f = fun v w g h -> let mk = fun a -> (match a with Zero -> One | One -> Other) in let _ = (match h with Zero -> (match mk g with One -> let _ = Two (w, v) in 0 | Other -> 0) | One -> let _ = Two (w, v) in 0 | Other -> let _ = Two (w, v) in 0) in ?|};
  (* That [x] is the length of a list with an element is no comparison. *)
  lists ^ {|let f = fun v l -> (fun x -> match l with LNil -> 0 | LCons (_, _) -> let _ = Two (x, v) in 0) ?|};
  {|let f = fun v g -> (fun x -> (fun h -> match g with Zero -> 0 | One -> let _ = Two (h, x) in 0) (match g with Zero -> v | One -> v)) ?|};
]

(* A type that holds on all inputs is stated without a condition. *)
let fixed_types = [
  (* Every arm needs it, or what is outside the match does. *)
  {|let f = fun v g -> (fun x -> (match g with Zero -> let _ = Two (x, v) in 0 | One -> let _ = Two (x, v) in 0)) ?|},
  "v : a, g : Gate n; a";
  {|let f = fun v g -> (fun x -> let _ = Two (x, v) in (match g with Zero -> let _ = Two (x, v) in 0 | One -> 0)) ?|},
  "v : a, g : Gate n; a";
  order ^ {|let f = fun v g -> (fun x -> (match g with LLo -> let _ = Two (x, v) in 0 | LHi -> let _ = Two (x, v) in 0)) ?|},
  "v : a, g : Level o; a";
  (* The arms cover all indices although one has a guard, or as four pairs do. *)
  {|let f = fun u v g -> (fun x -> match g with Zero when u <= 3 && 3 <= u -> let _ = Two (x, v) in 0 | Zero -> let _ = Two (x, v) in 0 | One -> let _ = Two (x, v) in 0) ?|},
  "u : Integer k, v : a, g : Gate n; a";
  {|let f = fun v g h -> (fun x -> match (g, h) with (Zero, Zero) -> let _ = Two (x, v) in 0 | (One, One) -> let _ = Two (x, v) in 0 | (Zero, One) -> let _ = Two (x, v) in 0 | (One, Zero) -> let _ = Two (x, v) in 0) ?|},
  "v : a, g : Gate k, h : Gate n; a";
  (* The index of [g] is known, or the type of [v] is written. *)
  {|let f = fun v g -> let _ = Two (g, Zero) in (fun x -> (match g with Zero -> let _ = Two (x, v) in 0 | _ -> 0)) ?|},
  "v : a, g : Gate 0; a";
  {|let f : ∀a, n. a → Gate n → Integer 0 = fun v g -> (fun x -> (match g with Zero -> let _ = Two (x, v) in 0 | One -> 0)) ?|},
  "v : a, g : Gate n; a";
  (* The hole is in the arm that needs it. *)
  {|let f = fun v g -> match g with Zero -> (fun x -> let _ = Two (x, v) in 0) ? | One -> 0|},
  "v : a, g : Gate n; given 0 = n; a";
  (* The premise is what the package of [root u] says of its index. *)
  {|external let root : ∀n. Integer n → ∃k[0 ≤ k ∧ k ≤ n]. Integer k = "fun x -> x"
let f = fun u v -> (fun x -> let a = root u in let _ = Two (x, v) in 0) ?|},
  "u : Integer n, v : a; a";
  (* Two bounds leave no integer over. *)
  {|let f = fun v u -> (fun x -> (match u with y when u <= 3 -> let _ = Two (x, v) in 0 | y when 2 <= u -> let _ = Two (x, v) in 0)) ?|},
  "v : a, u : Integer n; a";
  (* A list is empty or not. *)
  lists ^ {|let f = fun v l -> (fun x -> match l with LNil -> let _ = Two (x, v) in 0 | LCons (_, _) -> let _ = Two (x, v) in 0) ?|},
  "v : a, l : List (b, x); a";
]

(* A report beside another hole is made anew, and it has the notes too. *)
let two_holes_apart = [
  {|let f = fun v g -> let _ = ? in (fun x -> match g with Zero -> let _ = Two (x, v) in 0 | One -> 0) ?|},
  ["any type"; "b, 0 = n ⟹ b = a, " ^ type_notes];
  {|let f = fun v g b -> if b then ? else (match g with Zero -> v | One -> ?)|},
  ["c, 0 = n ⟹ c = a, " ^ type_notes; "c, 0 = n ⟹ c = a, " ^ type_notes];
]

(* The arms of a split state the same conditions as the split. *)
let split_types = [
  {|let f = fun v g -> (fun x -> (match g with Zero -> let _ = Two (x, v) in 0 | One -> 0)) (match True with ?)|},
  "b, 0 = n ⟹ b = a";
  {|let f = fun u v g -> (fun x -> (match g with Zero -> (match u with TBool -> let _ = Two (x, v) in 0) | One -> let _ = Two (x, v) in 0)) (match True with ?)|},
  "c, 1 = n ⟹ c = a, b = Bool ∧ 0 = n ⟹ c = a";
]

let check_shown source expected =
  assert_equal ~msg:source ~printer:Fun.id expected
    (Option.fold ~none:"no report" ~some:show_with_scope (report_of source))

let check_picked_index (source, expected, filling, ty) =
  check_shown source expected;
  let filled = filled_in_scope source filling in
  let types, _ = infer_types filled in
  assert_equal ~msg:filled ~printer:Fun.id ty
    (Holes.one_line Terms.pr_typscheme (List.assoc "f" types))

let check_package_report (source, report, filling) =
  let source = package_functions ^ source in
  assert_equal ~msg:source ~printer:Fun.id report
    (Option.fold ~none:"no report" ~some:show_report (report_of source));
  assert_equal ~msg:(filling ^ " in " ^ source) ~printer:show_outcome Accepted (fill source filling)

(* The let of [a] opens a package, and the let of [b] does not. *)
let check_opened_let () =
  assert_equal ~printer:Fun.id "Integer 0"
    (Option.fold ~none:"no report" ~some:show_report
       (report_of (package ^ {|let f = fun u -> (fun x -> let a = upz u in let _ = positive a in let b = x in let _ = positive b in positive (neg b)) ?|})))

(* Splits that an unresolved branch kept from a report before #1211: each with
   the report of the hole, and with the integers that inference accepts and
   refuses in the arm that is not dead. *)
let split_reports = [
  {|let f = fun u -> let s = signed zero in (fun h -> let m = (match u with y when 0 <= h -> assert false | _ -> True) in True) (match s with ?)|},
  "Integer n, n + 1 ≤ 0", ["minus"], ["zero"; "four"];
  {|let f = fun u -> let s = signed zero in (fun h -> let m = (match u with y when 0 <= h -> assert false | _ -> let _ = below h 3 in below u h) in True) (match s with ?)|},
  "Integer k, n ≤ k, k ≤ 3, k + 1 ≤ 0",
  (* Inference gives up on [zero] here. *)
  ["minus"; "(neg four)"], ["four"];
]

let check_split_report (source, expected, within, beyond) =
  let r = match report_of source with
    | Some r -> r
    | None -> assert_failure ("inference does not finish " ^ source) in
  assert_equal ~msg:source ~printer:Fun.id expected (show_report r);
  let arms = match r.Holes.split with
    | Some {Holes.arms; _} -> arms
    | None -> assert_failure ("no split: " ^ source) in
  (match arms with
   | [_, Holes.Open natural; _, Holes.Impossible] ->
     assert_equal ~msg:("Natural in " ^ source) ~printer:Fun.id expected (show_report natural)
   | _ -> assert_failure ("not one open arm: " ^ source));
  let outcome filling =
    fill source (sp "Natural k -> %s | Negative -> assert false" filling) in
  List.iter (fun (fillings, expected) -> List.iter (fun filling ->
      assert_equal ~msg:(filling ^ " in " ^ source) ~printer:show_outcome expected
        (outcome filling)) fillings)
    [within, Accepted; beyond, Out_of_range]

let check_boundary (source, within, beyond) =
  match report_of source with
  | None -> assert_failure ("inference does not finish " ^ source)
  | Some r ->
    let try_integer value =
      let ty = Terms.(TCons (CNam "Integer", [num (NumDefs.Cst (value, 1))])) in
      let admitted = admits ~callers:true r ty in
      let declare = sp "external let filled : Integer (%d) = \"0\"\n" value in
      value, admitted, match fill ~declare source "filled" with
        | Accepted -> "accepted"
        | Mismatch | Out_of_range -> "refused"
        | Gave_up -> "undecided" in
    assert_equal ~msg:source
      ~printer:(fun results -> String.concat ", " (List.map (fun (value, admitted, outcome) ->
          sp "%d admitted: %b, %s" value admitted outcome) results))
      [within, true, "accepted"; beyond, false, "refused"]
      (List.map try_integer [within; beyond])

(* Inference refused the replacement of each split and accepted the split
   filled (#1243). *)
let check_open_splits () =
  assert_equal ~msg:"a split whose other arm is dead" (Some Refused)
    (Option.map snd (judge_arms
      {|let f = fun u -> let s = signed zero in let h = (match s with ?) in let m = (match u with y when h <= u -> assert false | _ -> let _ = below h 3 in below u h) in let _ = (match s with Natural k -> True | Negative -> below h (neg u)) in let _ = below 1 h in True|}));
  let source = {|let f = fun u -> let k = efunction True -> ? | False -> 3 in let r = k True in True|} in
  let shown site = Option.map show_report (report_of ~site source) in
  assert_equal ~printer:(Option.value ~default:"no report")
    (Some "unavailable: hole requirement depends on an index or a type that inference picked")
    (shown Split);
  assert_equal (shown Expression) (shown Split)

(* Refused splits (#1206): each source with the split of its report, as text,
   and the replacement in JSON. *)
let refused_splits = [
  "the issue's program",
  {|datatype LR
datacons L : LR
datacons R : LR
let f = fun u -> let b = L in let rec g = fun k -> match b with ? in let _ = g 1 0 in g 1 + 1|},
  {|  split on LR:
    | L -> ?
      goal: unavailable: hole requirement depends on a later use of its result
      u : a
      b : LR
      g : ∀s, t. s → t
      k : c
    | R -> ?
      goal: unavailable: hole requirement depends on a later use of its result
      u : a
      b : LR
      g : ∀s, t. s → t
      k : c
|}, {|"(match b with | L -> ?\n| R -> ?)"|};
  (* The index of [three] is written, so no filling can make it negative. *)
  "an arm that contradicts a written index",
  {|external let three : Signed 3 = "3"
let f = fun u -> let rec g = fun k -> match three with ? in let _ = g 1 0 in g 1 + 1|},
  {|  split on Signed 3:
    | Natural integer_1 -> ?
      goal: unavailable: hole requirement depends on a later use of its result
      given: i = 3 ∧ 0 ≤ i
      u : a
      g : ∀r, s. r → s
      k : b
      integer_1 : Integer i
    | Negative -> assert false
|}, {|"(match three with | Natural integer_1 -> ?\n| Negative -> assert false)"|};
  (* The two patterns give [s] different types. *)
  "an arm that contradicts a written index, beside patterns that disagree",
  {|external let three : Signed 3 = "3"
let f = fun u -> let m = fun s -> (match s with TBool -> 0 | TInt -> 0) in let rec g = fun k -> match three with ? in let _ = g 1 0 in g 1 + 1|},
  {|  split on Signed 3:
    | Natural integer_1 -> ?
      goal: unavailable: hole requirement depends on a later use of its result
      given: i = 3 ∧ 0 ≤ i
      u : a
      m : Tag b → Integer 0
      g : ∀s, t. s → t
      k : c
      integer_1 : Integer i
    | Negative -> assert false
|}, {|"(match three with | Natural integer_1 -> ?\n| Negative -> assert false)"|};
  "an arm that contradicts the pattern around it",
  {|let f = fun s v -> match (s, v) with (Natural i, True) -> (let rec g = fun k -> match s with ? in let _ = g 1 0 in g 1 + 1) | _ -> 0|},
  {|  split on Signed n:
    | Natural integer_1 -> ?
      goal: unavailable: hole requirement depends on a later use of its result
      given: m = n ∧ j = n ∧ 0 ≤ j ∧ 0 ≤ m
      s : Signed n
      v : Bool
      i : Integer j
      g : ∀c, r. c → r
      k : a
      integer_1 : Integer m
    | Negative -> assert false
|}, {|"(match s with | Natural integer_1 -> ?\n| Negative -> assert false)"|};
  (* Inference picks 2 for the index of [u]. The filling [0] in the second arm
     makes it pick a negative one. *)
  "an arm that contradicts an index that inference picks",
  {|let f = fun u -> (fun x -> let m = (match u with y when x <= u -> assert false | _ -> let _ = positive x in below x 3) in m) (match signed u with ?)|},
  {|  split on Signed k:
    | Natural integer_1 -> ?
      goal: unavailable: hole requirement depends on an index or a type that inference picked
      given: i = k ∧ 0 ≤ i
      u : Integer k
      integer_1 : Integer i
    | Negative -> ?
      goal: unavailable: hole requirement depends on an index or a type that inference picked
      given: k + 1 ≤ 0
      u : Integer k
|}, {|"(match signed u with | Natural integer_1 -> ?\n| Negative -> ?)"|};
  (* Inference finds the precondition [2 ≤ n], and the filling [0] in the
     first arm gives another. *)
  "an arm that contradicts an inferred precondition",
  {|let f = fun u -> let h = (match signed (neg u) with ?) in let m = (match u with y when h <= u -> assert false | _ -> True) in let m = function y when u <= 2 -> below h 3 | _ -> True in True|},
  {|  split on Signed (-n):
    | Natural integer_1 -> ?
      goal: unavailable: hole requirement depends on an unresolved branch
      given: i = -n ∧ 0 ≤ i
      u : Integer n
      integer_1 : Integer i
    | Negative -> ?
      goal: unavailable: hole requirement depends on an unresolved branch
      given: -n + 1 ≤ 0
      u : Integer n
|}, {|"(match signed (neg u) with | Natural integer_1 -> ?\n| Negative -> ?)"|};
  "an arm that contradicts a local inferred precondition",
  {|let f = fun w -> let rec g = fun u -> let h = (match signed (neg u) with ?) in let m = (match u with y when h <= u -> assert false | _ -> True) in let m = function y when u <= 2 -> below h 3 | _ -> True in True in True|},
  {|  split on Signed (-k):
    | Natural integer_1 -> ?
      goal: unavailable: hole requirement depends on an unresolved branch
      given: i = -k ∧ 0 ≤ i
      w : a
      g : ∀j[2 ≤ j]. Integer j → Bool
      u : Integer k
      integer_1 : Integer i
    | Negative -> ?
      goal: unavailable: hole requirement depends on an unresolved branch
      given: -k + 1 ≤ 0
      w : a
      g : ∀i[2 ≤ i]. Integer i → Bool
      u : Integer k
|}, {|"(match signed (neg u) with | Natural integer_1 -> ?\n| Negative -> ?)"|};
  "an arm that contradicts a written precondition",
  {|let f : ∀n[0 ≤ n]. Signed n → Integer 0 = fun s -> let rec g = fun k -> match s with ? in let _ = g 1 0 in let _ = g 1 + 1 in 0|},
  {|  split on Signed n:
    | Natural integer_1 -> ?
      goal: unavailable: hole requirement depends on a later use of its result
      given: i = n ∧ 0 ≤ n ∧ 0 ≤ i
      s : Signed n
      g : ∀c, r. c → r
      k : a
      integer_1 : Integer i
    | Negative -> assert false
|}, {|"(match s with | Natural integer_1 -> ?\n| Negative -> assert false)"|};
  "an arm that contradicts a local written precondition",
  {|let f = fun u -> let rec h : ∀n[0 ≤ n]. Signed n → Integer 0 = fun s -> let rec g = fun k -> match s with ? in let _ = g 1 0 in let _ = g 1 + 1 in 0 in 0|},
  {|  split on Signed n:
    | Natural integer_1 -> ?
      goal: unavailable: hole requirement depends on a later use of its result
      given: i = n ∧ 0 ≤ n ∧ 0 ≤ i
      u : a
      h : ∀j[0 ≤ j]. Signed j → Integer 0
      s : Signed n
      g : ∀r, t. r → t
      k : b
      integer_1 : Integer i
    | Negative -> assert false
|}, {|"(match s with | Natural integer_1 -> ?\n| Negative -> assert false)"|};
  (* Inference accepts a value for the arm of [Natural], and then packs the
     branches of [k] one by one. *)
  "an arm that only a match in a package contradicts",
  {|let f = fun s -> let k = efunction y -> (match y with True -> s | False -> signed minus) in match s with ?|},
  {|  split on Signed -1:
    | Natural _ -> ?
      goal: unavailable: hole requirement depends on an index or a type that inference picked
    | Negative -> ?
      goal: unavailable: hole requirement depends on an index or a type that inference picked
      given: 0 ≤ 0
      s : Signed -1
      k : Bool → ∃.Signed -1
|}, {|"(match s with | Natural _ -> ?\n| Negative -> ?)"|};
  (* The other branches of [k] make [s] a pair of a [Tag Bool]. *)
  "an arm that only a package of branches contradicts",
  {|let f = fun u s -> let k = efunction y -> (match y with True -> (TBool, 0) | False -> (match u with True -> s | False -> (TBool, 1))) in let (t, _) = s in match t with ?|},
  {|  split on Tag Bool:
    | TBool -> ?
      goal: unavailable: hole requirement depends on an index or a type that inference picked
      u : Bool
      s : (Tag Bool, Integer n)
      k : Bool → ∃n.(Tag Bool, Integer n)
      t : Tag Bool
    | TInt -> ?
      goal: unavailable: hole requirement depends on an index or a type that inference picked
|}, {|"(match t with | TBool -> ?\n| TInt -> ?)"|};
  "a scrutinee of any type",
  {|let f = fun s -> let rec g = fun k -> match s with ? in let _ = g 1 0 in g 1 + 1|},
  {|  split on a: the scrutinee's type is not determined
|}, "null";
]

let check_split_shown (_, source, text, replacement) = match report_of source with
  | Some ({Holes.status = Holes.Unavailable _; split = Some split; _} as r) ->
    assert_equal ~msg:source ~printer:Fun.id text
      (Format.asprintf "%a" (fun ppf -> Holes.pr_split ppf) split);
    let json = Holes.json_split ~source:(prelude ^ source ^ "\n") r split in
    let shown = if replacement = "null" then {|"replacement": null}|}
      else {|"text": |} ^ replacement ^ "}}" in
    assert_bool json (String.ends_with ~suffix:shown json);
    List.iter (fun (pat, arm) ->
        let pat = Holes.one_line Terms.pr_pat pat in
        assert_bool (pat ^ " in " ^ json) (Aux.contains json (match arm with
            | Holes.Impossible -> sp {|{"pattern": "%s", "assert_false": true}|} pat
            | Holes.Open _ ->
              sp {|{"pattern": "%s", "assert_false": false, "status": "unavailable", |} pat)))
      split.Holes.arms
  | _ -> assert_failure ("not a refused split: " ^ source)

(* The whole report, with the variables that earlier definitions bind. *)
let check_refused_report () =
  let prelude = {|datatype Signed : int
datacons Natural : ∀n[0 ≤ n]. Integer n ⟶ Signed n
datacons Negative : ∀n[n ≤ -1]. Signed n
external let three : Signed 3 = "3"
|} in
  let source = {|let f = fun u -> let rec g = fun k -> match three with ? in let _ = g 1 0 in g 1 + 1|} in
  let reports = ref [] in
  infer ~prelude ~on_holes:(fun rs -> reports := rs @ !reports) source;
  assert_equal ~printer:Fun.id {|File "", line 5, characters 55-56:
Hole in f : ∀n, a. a → Integer n
  goal: unavailable: hole requirement depends on a later use of its result
  u : a
  g : ∀r, s. r → s
  k : b
  split on Signed 3:
    | Natural integer_1 -> ?
      goal: unavailable: hole requirement depends on a later use of its result
      given: i = 3 ∧ 0 ≤ i
      u : a
      g : ∀r, s. r → s
      k : b
      integer_1 : Integer i
    | Negative -> assert false
  in scope:
    three : Signed 3
|} (Format.asprintf "%a" (fun ppf -> Holes.pr_text ppf) !reports);
  assert_equal ~printer:Fun.id
    {|{"file": "three.gadt", "holes": [{"start": {"line": 5, "col": 55, "offset": 215}, "end": {"line": 5, "col": 56, "offset": 216}, "item": "f", "scheme": "∀n, a. a → Integer n", "status": "unavailable", "goal": "hole requirement depends on a later use of its result", "any_type": false, "given": [], "requires": [], "variables": [{"name": "u", "type": "a", "local": true}, {"name": "g", "type": "∀r, s. r → s", "local": true}, {"name": "k", "type": "b", "local": true}, {"name": "three", "type": "Signed 3", "local": false}], "split": {"scrutinee": "Signed 3", "reason": null, "arms": [{"pattern": "Natural integer_1", "assert_false": false, "status": "unavailable", "goal": "hole requirement depends on a later use of its result", "any_type": false, "given": ["i = 3", "0 ≤ i"], "requires": [], "variables": [{"name": "u", "type": "a", "local": true}, {"name": "g", "type": "∀r, s. r → s", "local": true}, {"name": "k", "type": "b", "local": true}, {"name": "integer_1", "type": "Integer i", "local": true}]}, {"pattern": "Negative", "assert_false": true}], "replacement": {"start": {"line": 5, "col": 38, "offset": 198}, "end": {"line": 5, "col": 56, "offset": 216}, "text": "(match three with | Natural integer_1 -> ?\n| Negative -> assert false)"}}}]}|}
    (Holes.to_json ~source:(prelude ^ source) ~file:"three.gadt" !reports)

(* The hole comes before an index that a package or a caller chooses, and its
   value must stay on one side of every such index. *)
let unfillable = [
  {|let f = fun b -> let p = ? in match b with Packed u -> assert num p <= u; True|},
  Out_of_range, Out_of_range;
  {|let f = fun b -> let h = ? in match b with Packed u -> assert num 2 * h <= 3; let _ = (match u with y when u <= 1 -> (let _ = h in 0) | _ -> 0) in assert num h <= u; True|},
  Out_of_range, Out_of_range;
  (* A filling makes the written type of [m] fail. *)
  {|let f = fun w -> let h = ? in let rec m : ∀n. Integer n → Bool = fun u -> let _ = Two (h, u) in True in True|},
  Out_of_range, Mismatch;
]

(* No value is above every index that [w] can hold, but the search does not
   establish that: it gives up, also when an integer fills the hole. *)
let unsettled =
  {|let f = fun w -> (fun x -> let y = (ematch w with Packed z -> z) in match x with z when x <= y -> assert false | _ -> 1) ?|},
  Gave_up, Gave_up

let show_outcome = function
  | Accepted -> "accepted"
  | Mismatch -> "mismatch"
  | Out_of_range -> "out of range"
  | Gave_up -> "gave up"

(* The outcome with the hole open, with an integer or a value of any type in
   it, and with a filling of another type. A search that gives up refuses
   nothing. *)
let check_unfillable (source, opened, integer) =
  let declare = {|external let any : ∀a. () → a = "fun () -> assert false"
|} in
  let check name expected outcome =
    assert_equal ~msg:(name ^ " in " ^ source) ~printer:show_outcome expected outcome in
  check "?" opened (fst (infer_filled ~on_holes:ignore source));
  check "any" integer (fill ~declare source "(any ())");
  List.iter (fun (name, text, _) ->
      check name (if List.mem name integers then integer else Mismatch) (fill source text))
    fillings

(* The base of #1285 did not finish these programs. The report must leave the
   recursive call an index of its own, so that [b + 1] or [b - 1] fits (#1267). *)
let check_aliased_call (used, report) =
  let source = sp "let rec g = fun u -> let b = (g True) in let rec a = b in let _ = %s in ?" used in
  List.iter (fun site ->
      match judge ~site source with
      | None -> assert_failure ("inference does not finish " ^ source)
      | Some found ->
        assert_equal ~msg:source
          ~printer:(fun (report, verdict) -> report ^ " -- " ^ show_verdict verdict)
          (report, Agrees) found)
    [Expression; Split]

(* A [right] test of the [program] must pass when each first attempt runs out of
   time, and name the program when the second attempts do too. The [wrong] test
   expects another mark, and must fail without a second attempt (#1489). Only the
   clock is replaced, so that this tests the limits that the suite runs with. *)
let check_out_of_time ~program ~right ~wrong =
  let limit = !limited_time in
  let seconds_tried = ref [] in
  let failure ~attempt test =
    seconds_tried := [];
    let attempt seconds work =
      seconds_tried := seconds :: !seconds_tried;
      attempt seconds work in
    match with_limited_time (fun ?attempt:_ source work -> limit ~attempt source work) test with
    | () -> None
    | exception OUnitTest.OUnit_failure msg -> Some msg in
  let tried seconds = List.mem seconds !seconds_tried in
  let printer = Option.value ~default:"no failure" in
  (* The first attempt has given its reports when its time ends. *)
  assert_equal ~msg:program ~printer None
    (failure right ~attempt:(fun seconds work ->
         if seconds = second_seconds then work ()
         else match work () with _ | exception _ -> raise Defs.Attempt_timeout));
  assert_bool "a second attempt" (tried second_seconds);
  assert_bool ("a wrong mark passes: " ^ program)
    (failure wrong ~attempt:(fun _ work -> work ()) <> None);
  assert_bool "a second attempt at a wrong mark" (not (tried second_seconds));
  match failure right ~attempt:(fun _ _ -> raise Defs.Attempt_timeout) with
  | Some msg when Aux.contains msg program && Aux.contains msg "ran out of time twice" -> ()
  | found -> assert_failure ("a program that never finishes: " ^ printer found)

let check_named_out_of_time () =
  let cause = "#1334: more calls than the compiler follows" in
  (* Like a program of that cause, with fewer calls to save time. Inference refuses
     some of its fillings, and a refusal must not lead to a second attempt. *)
  let program = integer_result ^ paired 1 ^ "0" in
  check_out_of_time ~program
    ~right:(fun () -> check_named cause (program, "Integer n", Agrees))
    ~wrong:(fun () -> check_named cause (program, "Integer n", Refused))

let check_family_out_of_time () =
  let family = List.hd costly_families in
  (* The program is one that inference types quickly. *)
  let index = 9 in
  let program = List.nth (programs ~seed:fixed_seed ~count:fixed_count family) index in
  let test marks () =
    let judged = judge_all (judge_filled Expression family) [program] in
    check_fixed_run ~mark ~show:show_verdict ~marks ~known:[] ~found:(disagreements judged)
      judged in
  check_out_of_time ~program ~right:(test (String.sub family.marks index 1)) ~wrong:(test "r")

let tests = suite_name >::: [
    "#1489: a named program that runs out of time" >:: check_named_out_of_time;
    "#1489: a program of a fixed run that runs out of time" >:: check_family_out_of_time;
    "#1285: a recursive call whose result has a local recursive alias" >:: (fun () ->
        List.iter check_aliased_call ["a + 1", "Integer k"; "positive a", "Integer k, 0 ≤ k"]);
    "#1285: inference refuses a hole that nothing can fill" >:: (fun () ->
        List.iter check_unfillable unfillable);
    "#1285: a hole above every packed index, where the search gives up" >:: (fun () ->
        check_unfillable unsettled);
    "#1101: one value meets every implication" >:: (fun () ->
        List.iter check_joint joint);
    "#1159: inference refuses what the joint report excludes" >:: (fun () ->
        List.iter (fun source ->
            assert_bool source (fill source "minus" = Out_of_range))
          [same_premise; nested_premises]);
    "#1152: a variable in scope fits any type" >::: List.map (fun (label, _, _, _ as case) ->
        label >:: (fun () -> check_scope case)) scopes;
    "#1100: the issues' programs" >::: List.map (fun (cause, entries) ->
        cause >:: (fun () -> List.iter (check_named cause) entries)) named;
    (* Each hole had a report in which an integer input was a fraction. The
       programs of #1251 have the same form, with integer inputs that fit. *)
    "#1427: no report where an input would be a fraction" >:: (fun () ->
        List.iter (fun source ->
            match infer ~on_holes:ignore source with
            | () -> assert_failure ("inference gives a type to " ^ source)
            (* The search gives the same message when it reaches a limit. *)
            | exception (Terms.NoAnswer (Defs.Num_sort, msg, _, _) as exn)
              when msg = Invargent_search.NumSort.abduction_failed_msg
                && outcome_of_failure exn = Out_of_range -> ()) [
          {|let f = fun u v b -> let _ = u + v in let rec m = fun k -> (?, 2 * u) in let h = m True in let _ = (let (c, d) = h in let _ = positive c in let _ = Two (d, v) in True) in let _ = (let rec g = fun x -> fun y -> (let _ = Two (x, y) in True) in g 1 (u + u)) in 0|};
          {|let f = fun u v -> let _ = u + v in let m = fun k -> Cell ? in let h = m True in let rec g = fun x -> v + 1 in let rec m = fun y -> Two (g y, 3 * v) in positive (content h)|};
          {|external let pk : ∀n. Integer n → ∃k[0 ≤ k]. (Integer n, Integer k) = "fun x -> (x, 0)"
let f = fun v -> let h = ? in let (c, d) = pk (3 * v) in let _ = Two (c, v + 1) in positive h|};
          {|let f = fun u v b -> let h = ? in let g = fun x -> Two (x, u + 1) in let _ = g (2 * v) in let r = (match b with True -> 3 * u | False -> u + 1) in positive h|};
          {|let f = fun u v b -> let _ = u + v in let h = ? in let _ = (match u with y when u <= 5 -> (let _ = Two (Cell (u + v), Cell v) in True) | _ -> True) in let rec g = fun x -> 3 * v in let rec m = fun y -> Two (g y, v + 1) in positive h|};
        ]);
    "#1151: a filling that keeps every arm reachable and one that does not" >:: (fun () ->
        List.iter check_deciding deciding);
    "#1151: the integers on both sides of a bound" >:: (fun () ->
        List.iter check_boundary boundaries);
    (* [Agrees] takes one filling that inference accepts, if it refutes none. *)
    "#1252: fillings that refute a wrong report" >:: (fun () ->
        List.iter check_refuted_claim refuted_claims);
    "#1313: a failure without an answer refuses nothing" >:: check_failures;
    "#1267: a filling refutes a report inside the result" >:: (fun () ->
        List.iter check_claim_inside_a_result claims_inside_a_result);
    "#1335: a filling refutes a report in a local function" >:: (fun () ->
        List.iter check_claim_in_a_local_function claims_in_a_local_function;
        List.iter check_kept_in_a_local_function kept_in_a_local_function);
    "#1363: a filling refutes a report beneath an opened package" >:: check_opened_value;
    "#1384: a filling refutes a condition on a type" >:: check_condition_on_type;
    "#1384: a filling refutes conditions on types that clash" >:: check_conditions_together;
    "#1436: a value of the caller refutes a report without its condition" >:: check_lost_condition;
    "#1436: a filling out of time leaves the pass undecided" >:: check_fillings_in_time;
    "#1436: a second pass out of time has no verdict" >:: (fun () ->
        assert_equal ~printer:show_second (Out_of_time [])
          (judge_again ~limit:0 {|let f = fun u -> (fun x -> True) ?|}));
    "#1254: fillings of the second pass that refute a wrong report" >:: (fun () ->
        List.iter check_refuted_again claims_refuted_again;
        check_kept_again ());
    "#1242: a note does not hide a lost requirement" >:: (fun () ->
        List.iter (fun (incomplete, claim) -> check_refuted_claim ?incomplete claim)
          lost_beside_a_note;
        List.iter check_lost_beside_a_dead_arm lost_beside_a_dead_arm);
    "#1210: inference accepts every filling beside an inferred package" >:: (fun () ->
        List.iter (fun (name, filling, _) ->
            assert_bool name (fill beside_package filling = Accepted)) fillings);
    "#1267: a filling whose type a recursive call changes" >:: (fun () ->
        List.iter (fun (source, filling) ->
            assert_equal ~msg:(filling ^ " in " ^ source) ~printer:show_outcome Accepted
              (fill source filling)) other_instances);
    "#1317: a filling whose type a call of a local function changes" >:: (fun () ->
        List.iter (fun (source, filling) ->
            assert_equal ~msg:(filling ^ " in " ^ source) ~printer:show_outcome Accepted
              (fill source filling)) other_local_instances);
    "#1317: a filling with different types at two chains of calls" >:: (fun () ->
        List.iter (fun (source, _, differs, fits) -> check_told_apart (source, differs, fits))
          shared_types);
    "#1334: a filling that a call past the limit refuses" >:: (fun () ->
        List.iter check_told_apart past_the_limit);
    "#1399: a filling that gives one type two indices" >:: (fun () ->
        List.iter (fun (source, _, outcome) -> check_told_apart ~outcome (source, "k", "0"))
          two_indices;
        List.iter (fun (source, _) ->
            assert_equal ~msg:source ~printer:show_outcome Accepted (fill source "k"))
          one_index_each);
    "#1420: a filling that breaks what a call asks" >:: (fun () ->
        List.iter (fun (source, _, outcome) -> check_told_apart ~outcome (source, "k", "0"))
          asked_at_calls;
        List.iter (fun (source, _) ->
            assert_equal ~msg:source ~printer:show_outcome Accepted (fill source "k"))
          ((missed_arm, "") :: allowed_at_calls));
    "#1492: a filling has the type that inference does not find" >:: (fun () ->
        List.iter (fun (source, typed) ->
            check_told_apart (source, "k", "0");
            assert_equal ~msg:typed ~printer:show_outcome Accepted (fill typed "k"))
          typed_by_the_rules);
    "#1492: a right report that is withheld beside a match" >:: (fun () ->
        List.iter (fun source ->
            assert_equal ~msg:source ~printer:show_outcome Accepted (fill source "k"))
          withheld_beside_a_match);
    "#1420: a guard that a function's argument decides" >:: (fun () ->
        List.iter (fun (source, report) ->
            assert_equal ~msg:source ~printer:Fun.id report
              (Option.fold ~none:"no report" ~some:show_report (report_of source)))
          [guard_through_function, local_result;
           guard_missed_through_function, "any type, n ≤ 5, the definition can ask more of its inputs than is listed here"];
        check_told_apart ~outcome:Out_of_range (guard_through_function, "k", "0"));
    "#1420: a package that the rest of the program makes empty" >:: (fun () ->
        List.iter (fun (source, report, outcome) ->
            assert_equal ~msg:source ~printer:Fun.id report
              (Option.fold ~none:"no report" ~some:show_report (report_of source));
            assert_equal ~msg:source ~printer:show_outcome Accepted (fill source "0");
            assert_equal ~msg:source ~printer:show_outcome outcome (fill source "k"))
          empty_packages;
        List.iter (fun source ->
            assert_bool source (match report_of source with
                | Some {Holes.status = Holes.Unavailable _; _} -> true
                | _ -> false);
            assert_equal ~msg:source ~printer:show_outcome Accepted (fill source "0");
            assert_bool source (fill source "k" <> Accepted))
          full_packages);
    "#1420: the limit on what a call copies" >:: (fun () ->
        (* Each round doubles the statements, as two calls in each definition of
           a chain do. *)
        let size = List.fold_left (fun n (_, (eqs, asks)) ->
            n + List.length eqs + List.length asks) 0 in
        let twice shift statements = List.concat_map (fun (key, (eqs, asks)) ->
            let moved = List.map (fun n -> n + shift) in
            [key, (eqs, asks); key, (moved eqs, moved asks)]) statements in
        let rec chain n statements =
          if n = 20 then statements else begin
            let next = Infer.join_statements 256 (twice (1 lsl n) statements) in
            assert_equal ~printer:string_of_int (min 256 (2 * size statements)) (size next);
            chain (n + 1) next
          end in
        assert_equal ~printer:string_of_int 1
          (List.length (chain 0 ["guard", ([], [0])]));
        assert_equal ["guard", ([1; 2; 3], [4; 5])]
          (Infer.join_statements 5 ["guard", ([3; 2; 1], [6; 5; 4]); "other", ([7], [])]);
        ignore (chain 0 ["one", ([0], []); "other", ([], [0])]));
    "#1420: a loop keeps its report" >:: (fun () ->
        List.iter (fun source ->
            assert_equal ~msg:source ~printer:Fun.id "any type"
              (Option.fold ~none:"no report" ~some:show_report (report_of source));
            assert_equal ~msg:source ~printer:show_outcome Accepted (fill source "0"))
          loops_with_bounds);
    "#1399: fillings of either type beneath a pattern" >:: (fun () ->
        List.iter (fun (source, fits, refused) ->
            List.iter (fun filling ->
                assert_equal ~msg:(filling ^ " in " ^ source) ~printer:show_outcome Accepted
                  (fill source filling)) fits;
            Option.iter (fun refused ->
                check_told_apart ~outcome:Mismatch (source, refused, List.hd fits)) refused)
          either_type);
    "#1358: calls that need their arm's types only together" >:: (fun () ->
        check_told_apart (calls_together_refused, "k", "0");
        assert_equal ~printer:show_outcome Accepted (fill calls_together "k"));
    "#1317: right reports that the rule withholds" >:: (fun () ->
        List.iter (fun source ->
            assert_equal ~msg:source ~printer:show_outcome Accepted (fill source "k"))
          withheld_right);
    "#1211: fillings that a picked index would exclude" >:: (fun () ->
        List.iter check_escape escapes;
        check_escape ~reason:"an unresolved branch" escape_to_equal_type);
    "#1318: reports that hold beside a package" >:: (fun () ->
        List.iter check_package_report package_reports);
    "#1337: what holds only where a package has a value" >:: (fun () ->
        List.iter check_conditional_report conditional_reports);
    "#1421: what no other hole removes" >:: (fun () ->
        List.iter check_filled_type filled_together;
        check_both_notes ();
        (* Every package that this program declares has a value. *)
        assert_equal ~printer:(String.concat "; ") ["any type, 0 ≤ n"; "any type, 0 ≤ n"]
          (reports_of (package ^ "let f = fun u -> (fun x -> let b = ? in positive u) ?"));
        List.iter (fun (source, refused) -> List.iter (fun fillings ->
            let filled = fill_each source fillings in
            assert_equal ~msg:filled ~printer:show_outcome Out_of_range
              (fst (infer_filled (package_functions ^ filled)))) refused) refused_together;
        assert_equal ~printer:show_outcome Mismatch
          (fst (infer_filled (package_functions ^
             "let f = fun u -> let rec h = True in let other = root minus in assert num h <= 3; True"))));
    "#1383: what the caller's index has to meet" >:: (fun () ->
        List.iter check_conditional_report caller_reports;
        List.iter check_filled_type filled_types);
    "#1211: a let that could open a package" >:: (fun () ->
        List.iter check_let_report let_reports;
        check_opened_let ());
    "#1211: splits that have a report again" >:: (fun () ->
        List.iter check_split_report split_reports);
    "#1100: fixed run" >::: List.map (fun family ->
        family.name >:: (fun () -> check_family (judge_filled Expression) family))
        (families @ costly_families);
    "#1171: a split reports what the hole reports" >::: List.map (fun family ->
        family.name >:: (fun () -> check_family_splits family))
        (families @ costly_families @ caller_families);
    "#1436: fixed run of what the callers must meet" >::: List.map (fun family ->
        family.name >:: (fun () -> check_family judge_filled_callers family)) caller_families;
    "#1528: fixed run beside another hole" >::: List.map (fun family ->
        family.name >:: (fun () ->
            check_family ~count:fixed_beside judge_filled_beside family)) beside_families;
    "#1528: a report beside another hole" >:: check_beside;
    "#1207: fixed run of arms" >::: List.map (fun family ->
        family.name >:: (fun () -> check_family judge_filled_arms family)) arm_families;
    "#1243: an open split is accepted like a filled one" >:: check_open_splits;
    "#1251: a report states what the program asks of its input" >:: check_beside_an_input;
    "#1490: an index that inference picks is no fact of the program" >:: (fun () ->
        List.iter check_picked_index picked_indices);
    "#1490: an index that the program fixes keeps its value" >:: (fun () ->
        List.iter (fun (source, expected) -> check_shown source expected) fixed_indices);
    "#1490: an index that inference picks beside another hole" >:: (fun () ->
        List.iter (fun (source, expected) ->
            assert_equal ~msg:source ~printer:(String.concat "\n") expected
              (List.map show_with_scope (raw_reports_of source))) picked_beside_a_hole);
    "#1524: a type that only some arms need is stated with their conditions" >:: (fun () ->
        List.iter (fun (source, expected, filling, ty, refused) ->
            check_picked_index (gate ^ source, expected ^ ", " ^ type_notes, filling, ty);
            List.iter (fun (refused, outcome) ->
                assert_equal ~msg:(refused ^ " in " ^ source) ~printer:show_outcome outcome
                  (fill (gate ^ source) refused)) refused) arm_types);
    "#1524: a type that no condition can give is not stated" >:: (fun () ->
        List.iter (fun source -> check_shown (gate ^ source)
            "; unavailable: hole requirement depends on an unresolved branch") withheld_types);
    "#1524: a filling can disable the premises" >:: (fun () ->
        List.iter check_premises_disabled premises_disabled);
    "#1524: each of two holes has its notes" >:: (fun () ->
        List.iter (fun (source, expected) ->
            assert_equal ~msg:source ~printer:(String.concat "\n") expected
              (List.map show_report (raw_reports_of (gate ^ source)))) two_holes_apart);
    "#1524: the arms of a split have its conditions" >:: (fun () ->
        List.iter (fun (source, expected) ->
            let source = gate ^ source in
            let r = Option.get (report_of source) in
            assert_equal ~msg:source ~printer:Fun.id (expected ^ ", " ^ type_notes) (show_report r);
            check_arms source r) split_types);
    "#1524: a type that holds on all inputs is stated without a condition" >:: (fun () ->
        List.iter (fun (source, expected) -> check_shown (gate ^ source) expected) fixed_types);
    "#1206: a refused split lists its arms" >::: List.map (fun (label, _, _, _ as case) ->
        label >:: (fun () -> check_split_shown case)) refused_splits;
    "#1206: a refused split reports its scope" >:: check_refused_report;
    "#1206: fixed run of refused splits" >::: List.map (fun family ->
        family.name >:: (fun () -> check_family judge_refused family)) refused_families;
    "#1207: a program that stops the judge does not stop a sweep" >:: check_raised;
    "#1207: the last line tells a full sweep from a short one" >:: check_conclusion;
    "#1283: a row states what its verdict gets wrong" >:: check_rows;
    "#1254: which reports count as judged again" >:: check_judged_twice;
  ] @ List.map (fun sweep ->
    sweep.title >::: List.map (fun family ->
        family.name >:: (fun () -> in_sweep (fun () -> sweep_family sweep family)))
        sweep.swept) sweeps
