(** Splices the condition a guard hole's report suggests into the program, and
    infers the result (#1158).

    Each program here has one [?] in place of a guard. Its report can make one
    of two claims that inference can test:
    - it offers an edit, so the program types with the edit for its guard;
    - it says that no guard is needed, so the program types whatever its guard
      is. {!uninformative} stands for such a guard: inference learns nothing
      from it.

    {!named} and {!families} list by cause the claims that inference is known
    not to confirm. A case fails when such a claim is not listed, and when
    inference confirms a listed claim or the report no longer makes it. A fix
    therefore removes the entries it closes. Each family also pins the {!mark}
    of every program it judges, so that a fix cannot close a gap by withholding
    correct reports.

    The test reads the edit that an editor would apply. A report that offers
    none makes no claim here, whether it says that no guard was found, that the
    question is undecided, or that the edit is withheld. In particular the test
    does not look for a guard that such a report missed (#1157). It runs
    without the checker. *)

open OUnit

let prelude = {|external let need_pos : ∀k[1 ≤ k]. Integer k → () = "fun _ -> ()"
external let positive : ∀n[0 ≤ n]. Integer n → Bool = "fun _ -> true"
external let id : ∀a. a → a = "fun x -> x"
external let close : ∀i, j[i ≤ j ∧ j ≤ i]. Integer i → Integer j = "fun x -> x"
external let unknown : Bool = "true"
|}

(* A [when] clause takes only comparisons. Its later arms learn nothing from
   its failure, so one that always holds tells inference nothing either. *)
let uninformative = function
  | Terms.Guard_when -> "0 <= 0"
  | Guard_if | Guard_eif -> "unknown"

type claim =
  | Suggests of string
  | No_guard_needed

type verdict =
  | Holds
  | No_claim
  | Rejected of claim
  | Gave_up of claim
  (** Inference stopped at one of its search limits. The user's program does
      not type, but another limit might show that the claim holds. *)
  | Timed_out of claim option
  (** The CPU limit of {!HoleFillTest.infer} came before the report, or while
      inference tested the claim. It depends on the box, so no list may name
      it, and it fails the fixed run and the sweep alike. *)

let show_claim = function
  | Suggests edit -> Printf.sprintf "Suggests %S" edit
  | No_guard_needed -> "No_guard_needed"

let show_verdict = function
  | Holds -> "Holds"
  | No_claim -> "No_claim"
  | Rejected claim -> Printf.sprintf "Rejected (%s)" (show_claim claim)
  | Gave_up claim -> Printf.sprintf "Gave_up (%s)" (show_claim claim)
  | Timed_out None -> "Timed_out None"
  | Timed_out (Some claim) -> Printf.sprintf "Timed_out (Some (%s))" (show_claim claim)

(** One character for each program of a family. *)
let mark = function
  | None -> '-'  (** Inference gives the hole no report. *)
  | Some Holds -> '='
  | Some No_claim -> 'r'
  | Some (Rejected _) -> '!'
  | Some (Gave_up _) -> '?'
  | Some (Timed_out _) -> 't'

let infer = HoleFillTest.infer ~prelude

(* Any other error, such as a syntax error, fails the case. *)
let is_refusal = function
  | Terms.Contradiction _ | Terms.NoAnswer _ -> true
  | Defs.Report_toplevel (msg, _) ->
    String.starts_with ~prefix:"The written type of f is a contract, and the inferred type needs more"
      msg
  | _ -> false

(** The verdict on [claim], which says that inference types [spliced]. *)
let verdict_of claim spliced =
  match infer spliced with
  | () -> Holds
  | exception (Defs.Attempt_timeout | Fun.Finally_raised Defs.Attempt_timeout) ->
    Timed_out (Some claim)
  | exception exn when Invargent_search.SearchChecks.is_solver_limit
        (Defs.save_solver_flags ()) exn -> Gave_up claim
  | exception exn when is_refusal exn -> Rejected claim

(** What the report on the hole of [source] claims, and the program that tests
    the claim. The report counts also when inference then refuses the
    program or reaches the CPU limit, because a user sees it all the same.
    @raise Defs.Attempt_timeout at the CPU limit, when it came before the
    report. *)
let claim_of source =
  let reports = ref [] in
  let timed_out =
    match infer ~on_holes:(fun rs -> reports := rs @ !reports) source with
    | () -> false
    | exception (Defs.Attempt_timeout | Fun.Finally_raised Defs.Attempt_timeout) -> true
    | exception exn when is_refusal exn -> false in
  match !reports with
  | [] -> if timed_out then raise Defs.Attempt_timeout else None
  | [{Holes.guard = None; _}] -> Some None
  | [{Holes.guard = Some g; _} as r] ->
    let full = prelude ^ source in
    let splice rep =
      let spliced = InvarGenTTest.apply_replacement ~source:full rep in
      let start = String.length prelude in
      String.sub spliced start (String.length spliced - start) in
    (match Holes.guard_replacement ~source:full r, g.guard_outcome with
     | Some rep, _ -> Some (Some (Suggests (String.trim rep.rep_text), splice rep))
     | None, Holes.Guard_not_needed ->
       let rep = {Holes.rep_start = r.loc.beg_pos; rep_end = r.loc.end_pos;
                  rep_text = uninformative g.guard_kind} in
       Some (Some (No_guard_needed, splice rep))
     | None, (Guard_abduced | Guard_failed | Guard_undecided) -> Some None)
  | rs -> assert_failure
            (Printf.sprintf "%d reports for %s" (List.length rs) source)

let judge source =
  match claim_of source with
  | exception Defs.Attempt_timeout -> Some (Timed_out None)
  | None -> None
  | Some None -> Some No_claim
  | Some (Some (claim, spliced)) -> Some (verdict_of claim spliced)

(** {2 Programs} *)

type family = {
  name : string;
  programs : string list;
  step : int;
  (** The suite judges every [step]th program. No length of the lists that
      [programs] combines shares a factor with [step], so the sample meets
      every choice. *)
  marks : string;  (** The {!mark} of each program that the suite judges. *)
  known : (string * (string * verdict) list) list;
  (** The claims among them that inference does not confirm, by cause. *)
}

let combine f xs ys zs =
  List.concat_map (fun x -> List.concat_map (fun y -> List.map (f x y) zs) ys) xs

let put use hole = TestFixtures.replace_all use ~sub:"@" ~by:hole

(* A guarded choice between the arms that a report compares. *)
let choices = [
  "if ? then need_pos x else ()"; "if ? then (need_pos x; 4) else 4";
  "if ? then x else 1"; "if b then (if ? then (need_pos x; 4) else 4) else 4";
  "match b with _ when ? -> (need_pos x; 4) | _ -> 4";
]

let places = [
  "@"; "if b then (@) else ()";
  "let rec l = fun i -> if i <= 3 then (@; l (i + 1)) else () in l 0";
]

(* What a program does with the choice's result. *)
let uses = [
  "assert num (@) <= 3; ()"; "assert num 5 <= (@); ()";
  "let y = @ in assert num y <= 3; ()"; "let y = id (@) in assert num y <= 3; ()";
  "assert num (@ + 1) <= 3; ()"; "let m = fun () -> (assert num (@) <= 3; ()) in ()";
  "let m = fun y -> (assert type (@) = y; need_pos y) in ()";
  "let y = (if b then @ else 5) in ()"; "let y = (if b then @ else ()) in ()";
  "let _ = @ in ()"; "@; ()"; "let _ = positive (@) in ()";
  "let h = fun () -> if b then need_pos (@) else () in h ()";
  "if @ <= x then () else ()"; "match @ with y when y <= 3 -> () | _ -> ()";
]

let written = "let f : ∀n. Integer n → Bool → () = fun x b -> "
let closure choice = "let g = fun () -> " ^ choice ^ " in "

(* The loops of #1154 and #1156. *)
let loop first second use =
  "let f : ∀n. Integer n → () = fun x -> let rec g k = if ? then " ^ first
  ^ " else " ^ second ^ " in " ^ use
let one_inner_if = "close (if x <= 0 then x else x - 1)"
let nested_inner_ifs =
  "close (if k <= x then (if 0 <= k then x - 1 else g (k + 1)) else (if k <= 0 then x else g k))"
let local_precondition = "let rec h y = assert num y <= (g y); () in "

let inner_index = "#1154: the inner branches need one index"
let precondition = "#1156: a local's inferred precondition fails at its call"
let differing = "#1156: only a guard that makes the branches' results equal would do"
let whatever = "#1156: the program does not type whatever the guard is"
let written_type = "the written type fails whatever the guard is"

let families = [
  { name = "a closure's branch"; step = 7;
    programs = combine (fun choice place use ->
        written ^ put place (closure choice ^ put use "g ()")) choices places uses;
    marks = "rrrrrrrrrrrrrrrrrrrr-r-r---=-----";
    known = [] };
  { name = "a captured closure's branch"; step = 7;
    programs = combine (fun choice place use ->
        written ^ closure choice ^ put place (put use "g ()"))
        choices (List.tl places) uses;
    marks = "rrrrrrrrrrrrr-----r=-r";
    known = [] };
  { name = "a branch in place"; step = 7;
    programs = combine (fun choice place use ->
        written ^ put place (put use ("(" ^ choice ^ ")"))) choices places uses;
    marks = "rrrrrrr!=!rr=rrrrrrr-=-=---=-----";
    known = [
      whatever, [
        {|let f : ∀n. Integer n → Bool → () = fun x b -> assert num ((if ? then (need_pos x; 4) else 4) + 1) <= 3; ()|},
        Rejected (Suggests "1 <= x");
        {|let f : ∀n. Integer n → Bool → () = fun x b -> if b then (let y = id ((if ? then (need_pos x; 4) else 4)) in assert num y <= 3; ()) else ()|},
        Rejected (Suggests "1 <= x");
      ];
    ] };
  { name = "a loop's branch"; step = 9;
    programs = combine loop
        ["g k"; "g (k - 1)"; "g (k + 1)"; "g (k - 1) + 1"; "(need_pos k; g (k - 1))";
         "(need_pos k; g (k - 1) + 1)"; "x"]
        ["k"; "0"; "x"; "g (k - 1)"; one_inner_if; nested_inner_ifs;
         "(if k <= 0 then 0 else k)"; "(if x <= 0 then x else g (k - 1))"]
        ["let _ = g x in ()"; "assert num x <= (g x); ()";
         local_precondition ^ "h 1"; local_precondition ^ "h 0"];
    marks = "==?r==!!=?rrrrr=?rrrrrr!r";
    known = [
      inner_index, [
        {|let f : ∀n. Integer n → () = fun x -> let rec g k = if ? then g k else close (if x <= 0 then x else x - 1) in let rec h y = assert num y <= (g y); () in h 1|},
        Gave_up (No_guard_needed);
        {|let f : ∀n. Integer n → () = fun x -> let rec g k = if ? then g (k - 1) else close (if k <= x then (if 0 <= k then x - 1 else g (k + 1)) else (if k <= 0 then x else g k)) in let rec h y = assert num y <= (g y); () in h 1|},
        Rejected (No_guard_needed);
        {|let f : ∀n. Integer n → () = fun x -> let rec g k = if ? then g (k + 1) else close (if x <= 0 then x else x - 1) in assert num x <= (g x); ()|},
        Gave_up (No_guard_needed);
        {|let f : ∀n. Integer n → () = fun x -> let rec g k = if ? then (need_pos k; g (k - 1)) else close (if x <= 0 then x else x - 1) in let _ = g x in ()|},
        Gave_up (Suggests "1 <= k");
      ];
      written_type, [
        {|let f : ∀n. Integer n → () = fun x -> let rec g k = if ? then g (k - 1) else (if x <= 0 then x else g (k - 1)) in let rec h y = assert num y <= (g y); () in h 0|},
        Rejected (No_guard_needed);
        {|let f : ∀n. Integer n → () = fun x -> let rec g k = if ? then x else g (k - 1) in let rec h y = assert num y <= (g y); () in h 0|},
        Rejected (No_guard_needed);
      ];
    ] };
]

(* The issues' own programs, and a correct neighbour of each. *)
let named = [
  "a correct report, which a fix must keep", [
    loop "g k" "x" "let _ = g x in ()", Holds;
    loop "(need_pos k; g (k - 1))" "0" (local_precondition ^ "h 0"), Holds;
    written ^ "let y = (if ? then (need_pos x; 4) else 4) in assert num y <= 4; ()", Holds;
    written ^ closure "if ? then need_pos x else ()" ^ "if b then (g (); ()) else ()", Holds;
    "let f : ∀n. Integer n → ∃k[0 ≤ k]. Integer k = fun x -> eif ? then x else 0", Holds;
    (* No guard is needed here, and [when] takes no Boolean. *)
    written ^ "match b with _ when ? -> () | _ -> ()", Holds;
  ];
  inner_index, [
    loop "g k" one_inner_if "let _ = g x in ()", Gave_up No_guard_needed;
    loop "g (k - 1)" nested_inner_ifs "let _ = g x in ()", Rejected No_guard_needed;
  ];
  precondition, [
    loop "(need_pos k; g (k - 1))" "0" (local_precondition ^ "h 1"),
    Rejected (Suggests "1 <= k");
  ];
  differing, [
    written ^ "let _ = positive (if ? then x else 1) in ()", Rejected (Suggests "0 <= x");
  ];
  whatever, [
    written ^ "let y = (if ? then (need_pos x; 4) else 4) in assert num y <= 3; ()",
    Rejected (Suggests "1 <= x");
    written ^ "assert num (if ? then (need_pos x; 4) else 4) <= 3; ()",
    Rejected (Suggests "1 <= x");
  ];
]

(** {2 Cases} *)

let judge_all = List.map (fun source -> source, judge source)

let unconfirmed judged =
  List.filter_map (function
      | source, Some (Rejected _ | Gave_up _ as verdict) -> Some (source, verdict)
      | _ -> None) judged

let timed_out judged =
  List.filter_map (function
      | source, Some (Timed_out _ as verdict) -> Some (source, verdict)
      | _ -> None) judged

let known_entries family = List.concat_map snd family.known

let check_family family =
  let judged = judge_all (List.filteri (fun i _ -> i mod family.step = 0) family.programs) in
  HoleFillTest.check_fixed_run ~mark ~show:show_verdict ~marks:family.marks
    ~known:(known_entries family) ~found:(unconfirmed judged) judged

let sweep_variable = "INVARGENT_GUARD_SWEEP"

let sweep_family family =
  match Sys.getenv_opt sweep_variable with
  | None | Some "" ->
    skip_if true ("a wide sweep; set " ^ sweep_variable ^ "=1 to run it")
  | Some _ ->
    let judged = judge_all family.programs in
    let count p = List.length (List.filter (fun (_, v) -> p v) judged) in
    Printf.printf "%s: %d programs, %d claims, %d confirmed\n%!" family.name
      (List.length judged)
      (count (function
           | None | Some (No_claim | Timed_out None) -> false
           | Some (Holds | Rejected _ | Gave_up _ | Timed_out (Some _)) -> true))
      (count (( = ) (Some Holds)));
    let listed = known_entries family @ List.concat_map snd named in
    let unlisted = List.filter (fun entry -> not (List.mem entry listed))
        (unconfirmed judged) in
    let list title entries =
      HoleFillTest.list_entries ~show:show_verdict
        (Printf.sprintf "%d %s" (List.length entries) title) entries in
    let problems =
      list "unconfirmed claims that no list names" unlisted
      @ list "programs that reached the CPU limit" (timed_out judged) in
    if problems <> [] then assert_failure (String.concat "\n" problems)

let check_named (source, verdict) =
  let printer = function None -> "no report" | Some v -> show_verdict v in
  assert_equal ~msg:source ~printer (Some verdict) (judge source)

(* Wrong claims about programs whose own reports are right. *)
let check_wrong_claims () =
  let source = written ^ "if ? then need_pos x else ()" in
  let expect claim guard verdict =
    assert_equal ~msg:guard ~printer:show_verdict verdict
      (verdict_of claim (TestFixtures.replace_all source ~sub:"?" ~by:guard)) in
  check_named (source, Holds);
  expect (Suggests "1 <= x") "1 <= x" Holds;
  expect (Suggests "0 <= x") "0 <= x" (Rejected (Suggests "0 <= x"));
  expect (Suggests "x <= 1") "x <= 1" (Rejected (Suggests "x <= 1"));
  expect No_guard_needed (uninformative Terms.Guard_if) (Rejected No_guard_needed)

let tests = "GuardFill" >::: [
    "#1158: a wrong claim is rejected" >:: check_wrong_claims;
    "#1158: the issues' programs" >::: List.map (fun (cause, entries) ->
        cause >:: (fun () -> List.iter check_named entries)) named;
    "#1158: fixed run" >::: List.map (fun family ->
        family.name >:: (fun () -> check_family family)) families;
    "#1158: wide sweep" >::: List.map (fun family ->
        family.name >:: (fun () -> sweep_family family)) families;
  ]
