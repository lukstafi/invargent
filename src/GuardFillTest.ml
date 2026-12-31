(** Splices the condition a guard hole's report suggests into the program, and
    infers the result (#1158).

    Each program here has one [?] in place of a guard. Its report can make one
    of three claims that inference can test:
    - it offers an edit, so the program types with the edit for its guard. A
      report can make this claim and the next one together;
    - it says that no guard is needed, so the program types with the
      {!uninformative} guard, from which inference learns nothing. Another
      guard can still contradict what a branch requires;
    - it says that no guard was found, so none types the program (#1157). The
      test tries each guard of {!menu}. It can only refute this claim, and it
      leaves the claim open when inference gives up on one of them.

    {!named} and {!families} list by cause the claims that inference is known
    not to confirm. A case fails when such a claim is not listed, and when
    inference confirms a listed claim or the report no longer makes it. A fix
    therefore removes the entries it closes. Each family also pins the {!mark}
    of every program it judges, so that a fix cannot close a gap by withholding
    correct reports.

    The test reads the edit that an editor would apply. A report makes no claim
    here when it says that the question is undecided or that the edit is
    withheld. The test runs without the checker, although a report can rest on
    it (#1155). *)

open OUnit

let prelude = {|external let need_pos : ∀k[1 ≤ k]. Integer k → () = "fun _ -> ()"
external let positive : ∀n[0 ≤ n]. Integer n → Bool = "fun _ -> true"
external let id : ∀a. a → a = "fun x -> x"
external let close : ∀i, j[i ≤ j ∧ j ≤ i]. Integer i → Integer j = "fun x -> x"
external let pick : ∀i, j[i ≤ j]. Integer i → Integer j → Integer j = "fun _ x -> x"
external let need_zero : Integer 0 → Bool = "fun _ -> true"
external let less : ∀i, j[i + 1 ≤ j]. Integer i → Integer j → () = "fun _ _ -> ()"
external let any : ∀m. () → Integer m = "fun _ -> 0"
external let unknown : Bool = "true"
|}

(* A [when] clause takes only comparisons. Its later arms learn nothing from
   its failure, so one that always holds tells inference nothing either. *)
let uninformative = function
  | Terms.Guard_when -> "0 <= 0"
  | Guard_if | Guard_eif -> "unknown"

(* Guards to look for one that a report missed: one that says nothing, and
   comparisons of the integers in scope. The conjunctions hold at one value of
   an index alone. *)
let menu kind variables =
  let bounds v = List.map (fun (a, b) -> a ^ " <= " ^ b)
      ["0", v; "1", v; "2", v; v, "0"; v, "1"] in
  let equal v w = Printf.sprintf "%s <= %s && %s <= %s" v w w v in
  let rec pairs = function
    | [] -> []
    | v :: rest ->
      List.concat_map (fun w -> [v ^ " <= " ^ w; w ^ " <= " ^ v; equal v w]) rest
      @ pairs rest in
  uninformative kind
  :: List.concat_map (fun v -> bounds v @ [equal v "0"; equal v "1"]) variables
  @ pairs variables

type claim =
  | Suggests of string
  | Suggests_unneeded of string
  (** The report offers the edit and also says that no guard is needed (#1308). *)
  | No_guard_needed
  | No_guard_found

type verdict =
  | Holds of claim
  | No_claim
  | Rejected of claim
  | Gave_up of claim
  (** Inference stopped without an answer, at a search limit for example, so it
      neither confirms the claim nor refutes it. *)
  | Timed_out of claim option
  (** In a sweep, the CPU limit of {!HoleFillTest.infer} came before the report,
      or while inference tested the claim. It depends on the box, so no list may
      name it, and it fails the sweep. The fixed run never gives this verdict:
      a program that runs out of time there has a second attempt, and then
      {!HoleFillTest.with_second_attempt} fails the case. *)
  | Raised of string
  (** The program stopped the judge, which may be a fault of the compiler or of
      the test. The other programs still have their verdicts. *)

let show_claim = function
  | Suggests edit -> Printf.sprintf "Suggests %S" edit
  | Suggests_unneeded edit -> Printf.sprintf "Suggests_unneeded %S" edit
  | No_guard_needed -> "No_guard_needed"
  | No_guard_found -> "No_guard_found"

let show_verdict = function
  | Holds claim -> Printf.sprintf "Holds (%s)" (show_claim claim)
  | No_claim -> "No_claim"
  | Rejected claim -> Printf.sprintf "Rejected (%s)" (show_claim claim)
  | Gave_up claim -> Printf.sprintf "Gave_up (%s)" (show_claim claim)
  | Timed_out None -> "Timed_out None"
  | Timed_out (Some claim) -> Printf.sprintf "Timed_out (Some (%s))" (show_claim claim)
  | Raised msg -> Printf.sprintf "Raised %S" msg

(** One character for each program of a family. *)
let mark = function
  | None -> '-'  (** Inference gives the hole no report. *)
  | Some (Holds _) -> '='
  | Some No_claim -> 'r'
  | Some (Rejected _) -> '!'
  | Some (Gave_up _) -> '?'
  | Some (Timed_out _) -> 't'
  | Some (Raised _) -> 'x'

let infer = HoleFillTest.infer ~prelude

let is_timeout = HoleFillTest.is_timeout

(** The verdict on [claim], which says that inference types each of the
    [spliced] programs, or none of them. *)
let verdict_of claim spliced =
  let judge_one source = match infer source with
    | () -> Holds claim
    | exception exn when is_timeout exn -> Timed_out (Some claim)
    | exception exn ->
      if HoleFillTest.outcome_of_failure exn = HoleFillTest.Gave_up then Gave_up claim
      else Rejected claim in
  let rec all = function
    | [] -> Holds claim
    | source :: rest -> match judge_one source with Holds _ -> all rest | v -> v in
  (* A program that inference gives up on may have a type. *)
  let rec none verdict = function
    | [] -> verdict
    | source :: rest ->
      match judge_one source with
      | Holds _ -> Rejected claim
      | Timed_out _ as v -> v
      | Gave_up _ as v -> none v rest
      | _ -> none verdict rest in
  match claim with
  | Suggests _ | Suggests_unneeded _ | No_guard_needed -> all spliced
  | No_guard_found -> none (Holds claim) spliced

(** What the report on the hole of [source] claims, and the programs that test
    the claim. The report counts also when inference then refuses the
    program or reaches the CPU limit, because a user sees it all the same.
    @raise Defs.Attempt_timeout at the CPU limit, when it came before the
    report. *)
let claim_of source =
  let reports = ref [] in
  let timed_out =
    match infer ~on_holes:(fun rs -> reports := rs @ !reports) source with
    | () -> false
    | exception exn when is_timeout exn -> true
    | exception exn -> ignore (HoleFillTest.outcome_of_failure exn); false in
  match !reports with
  | [] -> if timed_out then raise Defs.Attempt_timeout else None
  | [{Holes.guard = None; _}] -> Some None
  | [{Holes.guard = Some g; _} as r] ->
    let full = prelude ^ source in
    let splice rep =
      let spliced = InvarGenTTest.apply_replacement ~source:full rep in
      let start = String.length prelude in
      String.sub spliced start (String.length spliced - start) in
    let fill text = splice {Holes.rep_start = r.loc.beg_pos; rep_end = r.loc.end_pos;
                            rep_text = text} in
    let integers = List.filter_map (fun b ->
        match b.Holes.scheme with
        | [], _, Terms.TCons (c, _) when b.local && c = Terms.integertype -> Some b.name
        | _ -> None) r.bindings in
    let unguarded = fill (uninformative g.guard_kind) in
    (match Holes.guard_replacement ~source:full r, g.guard_outcome with
     | Some rep, Holes.Guard_not_needed ->
       Some (Some (Suggests_unneeded (String.trim rep.rep_text), [splice rep; unguarded]))
     | Some rep, _ -> Some (Some (Suggests (String.trim rep.rep_text), [splice rep]))
     | None, Holes.Guard_not_needed ->
       Some (Some (No_guard_needed, [unguarded]))
     | None, Guard_failed -> Some (Some (No_guard_found, List.map fill (menu g.guard_kind integers)))
     | None, (Guard_abduced | Guard_undecided) -> Some None)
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
let curried first second use =
  "let f : ∀n. Integer n → () = fun x -> let rec g k m = if ? then " ^ first
  ^ " else " ^ second ^ " in " ^ use
let one_inner_if = "close (if x <= 0 then x else x - 1)"
let nested_inner_ifs =
  "close (if k <= x then (if 0 <= k then x - 1 else g (k + 1)) else (if k <= 0 then x else g k))"
let local_precondition = "let rec h y = assert num y <= (g y); () in "

(* A branch with a recursive definition of its own (#1155), the other branch,
   and the loop's use beside the order of the two. *)
let own_definitions = [
  "let rec h j = j in h k"; "let rec h j = j + 1 in h k"; "let rec h j = 0 in h k";
  "let rec h j = x in h k"; "let rec h j = if j <= 0 then x else h (j - 1) in h k";
  "let rec h j = if j <= 0 then j else h (j - 1) in h k";
  "let rec h j = if j <= 0 then g (k - 1) else h (j - 1) in h k";
  "let rec h j = (need_pos j; j) in h k";
  "let rec h j = if j <= 5 then need_pos j else () in (h k; k)";
  "let rec h i j = pick i j in let z = g k in h (z + 1) z";
  "let rec h j = (let rec l i = j in l 0) in h k";
  "let rec h j = j in let _ = h unknown in h k";
  "let rec h j = " ^ one_inner_if ^ " in h k";
]
let own_definition own other (own_first, use) =
  let own = "(" ^ own ^ ")" in
  if own_first then loop own other use else loop other own use

(* A loop whose definition, or one inside it, holds the choice, below a caller
   that wants a value of the type [result] (#1200). *)
let returning result use nested choice =
  let body = if nested then "(let rec o i = (" ^ choice ^ ") in o k)" else choice in
  "let f : ∀n. Integer n → " ^ result ^ " = fun x -> let rec g k = " ^ body ^ " in " ^ use
let choose (first, second) = "if ? then " ^ first ^ " else " ^ second

(* What a branch requires for itself, and whether the branch comes first. The
   requirement can hold for every argument that the loop meets, for some, or
   for none. *)
let requirements =
  let either = [
    "(need_pos k; 0)"; "(need_pos k; g (k - 1))"; "(need_pos k; g (k + 1))"; "(need_pos x; k)";
    "(less x (x + 1); 1)"; "(if 0 <= k then (if 0 <= k then g k else x - 1) else x)";
  ] in
  (* Guards of [menu] take inference to a search limit when this comes first. *)
  (false, "(less x (x - 1 + 1); 1)")
  :: List.concat_map (fun arm -> [false, arm; true, arm]) either

(* The causes of #1199. A loop [g] whose guard has to make the argument of
   [need_pos] positive, below what uses it. *)
let guarded_loops = List.concat_map (fun first -> List.map (fun second -> first, second)
                                        ["0"; "k"; "x"])
    ["(need_pos k; g (k - 1))"; "(need_pos k; g (k - 1) + 1)"; "(need_pos k; k)";
     "(need_pos x; g (k - 1))"]

(* A caller that calls itself, with an argument that may leave the range where
   the result of [g] meets the assertion. *)
let self_caller choice assertion again =
  returning "()" ("let rec h y = " ^ assertion ^ "; " ^ again) false (choose choice)

(* Only the branches show that the parameter of [h] is an integer. *)
let branch_argument choice use call =
  "let f : ∀n. Integer n → () = fun x -> let rec h z = let y = (" ^ choose choice ^ ") in "
  ^ use ^ " in " ^ call

(* A [match] on the choice, with an arm that may be unreachable. *)
let matched choice clause place =
  written ^ put place ("match (" ^ choose choice ^ ") with " ^ clause)

(* The index of [w] is the enclosing definition's, and is open while inference
   looks for the precondition of [h]. *)
let captured choice definition call =
  returning "()" ("let w = g x in " ^ definition ^ " in " ^ call) false (choose choice)

(* Nothing calls [h]. *)
let uncalled choice first rest =
  returning "()" ("let rec h y = " ^ first ^ rest ^ " in ()") false (choose choice)

(* A guard that can need arithmetic, in a program that has none, and a second
   definition before [f] or after it (#1238). *)
let beside_definition (a, b, c) choice (written, (before, after)) =
  Printf.sprintf "external let need : ∀i, j[%d ≤ %d i + %d j]. Integer i → Integer j → () = \
                  \"fun _ _ -> ()\"\n" c a b
  ^ before ^ "let f" ^ (if written then " : ∀i, j. Integer i → Integer j → () = fun x y -> "
                        else " x y = ") ^ choice ^ after

let needing_choices = [
  "if ? then need x y else ()"; "match x with _ when ? -> need x y | _ -> ()";
  "let u = (if ? then (need x y; 4) else 4) in ()";
  "let rec k z = if ? then (need z y; k z) else () in k x";
]

let either_way seconds = List.concat_map (fun written ->
    List.map (fun second -> written, second) seconds) [true; false]
let on_both_sides definition = [definition ^ "\n", ""; "", "\n" ^ definition]

(* An [eif] that takes its result type from its arms, alone, under a [let] and
   in a loop, with a later definition or none (#1306). *)
let unwritten choice place later = put place ("(eif ? then " ^ choice ^ ")") ^ later

(* The package of such an [eif] never leaves the definition, but its arms say
   something of the arguments. *)
let kept_local choice place call =
  "external let same : ∀a. a → a → () = \"fun _ _ -> ()\"\nlet f x y = "
  ^ put place ("(eif ? then " ^ choice ^ ")") ^ call

(* One branch of a local function or of an [eif] asks something of its
   arguments, or both do (#1385). *)
let own_need choice place header = header ^ put place ("(" ^ choice ^ ")")

let caller = "", "\nlet later () = f 0 3"
let plain_definition = "let h : ∀n. Integer n → () = fun x -> if x <= 0 then () else ()"
(* This [assert false] needs no assertion goal. *)
let checked_definition =
  "let h : ∀n[1 ≤ n]. Integer n → () = fun x -> match x with y when y <= 0 -> assert false | _ -> ()"
(* This one needs a goal, and the first arithmetic in a program turns goals off.
   Inference takes two seconds for the definition. *)
let goal_definition = {|datatype Nat
datacons Z : Nat
datacons S : Nat ⟶ Nat
let rec run : ∀x, n[1 ≤ x ∧ x ≤ n ∧ n ≤ 2]. Integer n → Nat → ∃l[0 ≤ l ∧ l ≤ n ∧ min (l + 1 + -x, x + 1 + -l) ≤ 0]. Integer l =
  fun size -> efunction Z -> 0 | S d -> let prior = run size d in
    (match prior with r when 1 <= r && r <= size -> assert false | _ -> 0)|}

let inner_index = "#1154: no claim where the inner branches need one index"
let no_answer =
  "#1313: a type error that no guard repairs, where inference gives up on some guards"
let dead_arm = "#1199: the result makes an arm of a later match unreachable"

(* The branches have two types, or the program uses the result at a third. No
   guard changes that, but for some of {!menu} the search for types stops
   without an answer. *)
let ill_typed =
  List.concat_map (fun second -> List.map (fun (result, use) ->
      returning result use false (choose ("0", second)))
      ["Integer 0", "g x"; "()", "let _ = g x in ()"; "()", "assert num x <= (g x); ()"])
    ["True"; "()"]
  @ List.map (fun (choice, use) -> written ^ closure ("if ? then " ^ choice) ^ use) [
    "need_pos x else ()", "assert num (g ()) <= 3; ()";
    "need_pos x else ()", "assert num 5 <= (g ()); ()";
    "need_pos x else ()", "let y = g () in assert num y <= 3; ()";
    "need_pos x else ()", "assert num (g () + 1) <= 3; ()";
    "need_pos x else ()", "let m = fun y -> (assert type (g ()) = y; need_pos y) in ()";
    "need_pos x else ()", "if g () <= x then () else ()";
    "(need_pos x; 4) else 4", "g (); ()"; "x else 1", "g (); ()"]
  @ List.map (fun choice -> written ^ "let y = " ^ choice ^ " in assert num y <= 3; ()")
    ["(if ? then need_pos x else ())"; "id ((if ? then need_pos x else ()))"]

let families = [
  { name = "a closure's branch"; step = 7;
    programs = combine (fun choice place use ->
        written ^ put place (closure choice ^ put use "g ()")) choices places uses;
    marks = "?rrrrrr=rrrr=rrrrrrr-r-r---=-----";
    known = [no_answer, [List.nth ill_typed 6, Gave_up No_guard_found]] };
  { name = "a captured closure's branch"; step = 7;
    programs = combine (fun choice place use ->
        written ^ closure choice ^ put place (put use "g ()"))
        choices (List.tl places) uses;
    marks = "rrrrrrrrrrrrr-----r=-r";
    known = [] };
  { name = "a branch in place"; step = 7;
    programs = combine (fun choice place use ->
        written ^ put place (put use ("(" ^ choice ^ ")"))) choices places uses;
    marks = "=r=r=rrr=rrr=rrrrrrr-=-=---=-----";
    known = [] };
  { name = "a loop's branch"; step = 9;
    programs = combine loop
        ["g k"; "g (k - 1)"; "g (k + 1)"; "g (k - 1) + 1"; "(need_pos k; g (k - 1))";
         "(need_pos k; g (k - 1) + 1)"; "x"]
        ["k"; "0"; "x"; "g (k - 1)"; one_inner_if; nested_inner_ifs;
         "(if k <= 0 then 0 else k)"; "(if x <= 0 then x else g (k - 1))"]
        ["let _ = g x in ()"; "assert num x <= (g x); ()";
         local_precondition ^ "h 1"; local_precondition ^ "h 0"];
    marks = "==rr==rr=rr==rr=rr=rrrrrr";
    known = [] };
  { name = "a curried loop's branch"; step = 3;
    programs = combine curried
        ["g (k - 1) m + 1"; "g (k - 1) (m + 1)"; "g k (m - 1) + 1"; "g m k";
         "(need_pos k; g (k - 1) m + 1)"]
        ["k + m"; "k"; "m"; "x"] ["let _ = g x 1 in ()"; "assert num x <= (g x 1); ()"];
    marks = "=======r=r==rr";
    known = [] };
  { name = "a branch beside a package"; step = 5;
    programs = combine (fun package choice use ->
        written ^ "let y = " ^ package ^ " in " ^ put use ("(" ^ choice ^ ")"))
        ["eif b then x + 1 else x"; "eif x <= 0 then 0 else x"; "eif b then 3 else 4"]
        ["if ? then need_pos y else ()"; "if ? then (need_pos y; 4) else 4";
         "if ? then need_pos x else ()"; "if ? then need_pos (y - 1) else ()"]
        ["let _ = @ in ()"; "let g = fun () -> @ in let _ = g () in ()"];
    marks = "=====";
    known = [] };
  { name = "a branch beside a sequence"; step = 7;
    programs = combine (fun choice place use ->
        written ^ put place (put use ("(" ^ choice ^ ")")))
        choices places
        ["@; ()"; "(); @"; "(); @; ()"; "(if b then @ else ()); ()"];
    marks = "===rrr---";
    known = [] };
  { name = "a branch's own definition"; step = 9;
    programs = combine own_definition own_definitions
        ["k"; "x"; "0"; "g (k - 1)"; "g (k - 1) + 1"; "k + 1"; "(need_pos k; g (k - 1))"]
        (List.concat_map (fun use -> [false, use; true, use])
           ["let _ = g x in ()"; "assert num x <= (g x); ()"; local_precondition ^ "h 0";
            "let rec h y = (let _ = pick (g 1) (g y) in ()) in ()"]);
    marks = "==rr=rrrrr==r=r=rrr=rr=rr==rrrr=rrrrrrr===r==rrrrr==rr=rrrrrrrr=rr=rr=rr=rrrrrrrr";
    known = [] };
  { name = "a caller that wants another type"; step = 7;
    programs = combine (fun nested choice (result, use) ->
        returning result use nested (choose choice))
        [false; true]
        (List.concat_map (fun first -> List.map (fun second -> first, second)
                             ["0"; "k"; "x"; "True"; "()"])
           ["g (k - 1)"; "g k"; "0"; "k"])
        ["Bool", "g x"; "()", "g x"; "Integer n", "g x"; "Integer 0", "g x"; "Integer 1", "g x";
         "Integer n", "g 0"; "()", "let _ = g x in ()"; "()", "assert num x <= (g x); ()";
         "Bool", "positive (g x)"];
    marks = "rr=rrr=r=r=rrrrrrrr?rrrrrrrrr=r=r=r==rr=rrrrrrrrrrrr";
    known = [no_answer, [List.nth ill_typed 5, Gave_up No_guard_found]] };
  { name = "a loop that returns a function"; step = 7;
    programs = combine (fun nested choice (result, use) ->
        returning result use nested (choose choice))
        [false; true]
        (List.concat_map (fun first -> List.map (fun second -> first, second)
                             ["need_zero"; "positive"; "(fun m -> positive m)"; "(fun m -> m)";
                              "less k"])
           ["g (k - 1)"; "positive"; "need_zero"])
        ["Integer 1 → Bool", "g x"; "Integer 0 → Bool", "g x"; "Integer n → Bool", "g x";
         "Bool → Bool", "g x"; "Bool", "g x 1"; "Bool", "g x 0"; "()", "let _ = g x in ()";
         "Integer 1", "g x 1"];
    marks = "rr=rrrr==rrrrrrrrr=rr=r==r=rrrr=rrr";
    known = [] };
  { name = "a branch's own requirement"; step = 5;
    programs = combine (fun first (own_first, second) (header, use) ->
        let first, second = if own_first then second, first else first, second in
        header ^ "let rec g k = " ^ choose (first, second) ^ " in " ^ use)
        ["g (k - 1)"; "g k"; "0"; "k"]
        requirements
        ["let f x = ", "g x"; "let f x = ", "g 0"; "let f x = ", "let _ = g x in ()";
         "let f x = ", "let _ = g 3 in ()";
         "let f : ∀n. Integer n → () = fun x -> ", "let _ = g x in ()";
         "let f : ∀n[1 ≤ n]. Integer n → () = fun x -> ", "let _ = g x in ()";
         "let f : ∀n[1 ≤ n]. Integer n → () = fun x -> ", "assert num 0 <= (g x); ()"];
    marks = "rr========rrr===rrrr==============rrrr=========rrrrrrrrrrrrrrrrrr===rrrrr";
    known = [] };
  { name = "a caller that calls itself"; step = 11;
    programs = combine self_caller guarded_loops
        ["assert num y <= (g y)"; "assert num (g y) <= y"; "assert num (g y) <= 0";
         "assert num y <= (g x)"]
        ["h (y + 1) in h 0"; "h (y - 1) in h 0"; "h y in h 1"; "h (y + 1) in ()";
         "(if y <= 3 then h (y + 1) else ()) in h 0"];
    marks = "r=rrrrrr=rrrr=rrr=rrrr";
    known = [] };
  { name = "an argument that only the branches show to be an integer"; step = 7;
    programs = combine branch_argument
        ["(need_pos x; z)", "z"; "(need_pos z; z)", "z"; "(need_pos x; z)", "0";
         "(need_pos z; 4)", "z"; "z", "(need_pos x; z)"]
        ["assert num y <= 4; ()"; "assert num 1 <= y; ()"; "assert num y <= x; ()";
         "need_pos y"; "()"; "assert num y <= 4; h (z - 1)"]
        ["h 5"; "h 4"; "h x"; "()"];
    marks = "r=r=r==rrrrrrrrr==";
    known = [] };
  { name = "a match on the choice"; step = 7;
    programs = combine matched
        ["(need_pos x; 4)", "4"; "(need_pos x; x)", "x"; "(need_pos x; 4)", "3";
         "(need_pos x; x)", "4"]
        ["y when y <= 3 -> () | _ -> ()"; "y when y <= 4 -> () | _ -> ()";
         "y when 4 <= y -> () | _ -> ()"; "y when y <= x -> () | _ -> ()";
         "y when y <= 3 -> () | y -> need_pos y";
         "y when y <= 4 && 4 <= y -> () | y when y <= 3 -> () | _ -> ()"]
        places;
    marks = "r=r==rrrrrr";
    known = [] };
  { name = "a result that a later definition captures"; step = 11;
    programs = combine captured guarded_loops
        ["let rec h y = assert num y <= w; ()"; "let rec h y = assert num w <= y; ()";
         "let h = fun y -> assert num y <= w; ()"; "let rec h y = less y (w + 1); ()";
         "let rec h : ∀i[i ≤ 0]. Integer i → () = fun y -> assert num y <= w; ()"]
        ["()"; "h 0"; "h x"; "h w"];
    marks = "=rrr=rrr=rrrrrrrrrrr=r";
    known = [] };
  { name = "a definition that nothing calls"; step = 7;
    programs = combine uncalled guarded_loops
        [""; "assert num 1 <= y; "; "assert num y <= 0; "]
        (["assert num 1 <= (g y); ()"; "assert num (g y) <= 0; ()"; "assert num y <= (g y); ()";
          "assert num (g y) <= (g x); ()"; "assert num y <= (g x); ()";
          "assert num 1 <= (g (y - 1)); ()"; "assert num (g y) <= x; ()"]
         @ List.map (fun body ->
             "let rec j : ∀m. Integer m → () = fun v -> let z = any () in " ^ body ^ " in ()")
           ["assert num v <= z + (g y); assert num z + (g y) <= v; ()";
            "assert num v <= z + (g y); ()"; "assert num z <= (g y); assert num (g y) <= z; ()"]);
    marks = "r=r==rrrr=r==rrrrr=rrrrrrrrrrr=rr==rrrr=r==rrrrr==r=";
    known = [] };
  { name = "a guard that brings the first arithmetic"; step = 5;
    programs = combine beside_definition
        [1, -1, 1; 2, -1, 0; 1, 1, 3; -1, -1, 2; 1, 2, 1; 1, -1, 0; 1, 0, 1]
        needing_choices
        (either_way (("", "") :: caller :: on_both_sides plain_definition
                     @ on_both_sides checked_definition));
    marks = "=rr====rr====rr====rr====rr====rr====rr====rr=======================";
    known = [] };
  { name = "a guard that turns off an assertion goal"; step = 11;
    programs = combine beside_definition [1, -1, 1; 1, -1, 0] needing_choices
        (either_way (on_both_sides goal_definition));
    marks = "rr=";
    known = [] };
  { name = "an eif without a written type"; step = 7;
    programs = combine unwritten
        ["x else x"; "x else 0"; "x else x + 1"; "(need_pos x; x) else 0"; "x else (need_pos x; x)";
         "x else ()"; "x else (eif x <= 0 then 0 else x)"; "(eif x <= 0 then x else 0) else x";
         "x else (let rec h j = j in h x)"; "(let y = x + 1 in eif unknown then y else x) else 0";
         "x else (ematch x with y when y <= 0 -> 0 | y -> y)"]
        ["let f x = @"; "let f : ∀n. Integer n → ∃k. Integer k = fun x -> let y = @ in y";
         "let f x = let y = @ in y"; "let rec f = efunction x -> @";
         "let f x = let rec g x = @ in let y = g x in y"]
        [""; "\nlet later x = f x"; "\nlet later x = let y = f x in need_pos y"; "\nlet later () = f 0"];
    marks = "=r==r==rr=rrr==r=rr==rr===rrr=rr";
    known = [] };
  { name = "an eif whose package stays local"; step = 7;
    programs = combine kept_local
        ["x else x + 1"; "same x y else ()"; "x else y"; "x else x"; "(need_pos x; x) else 0"]
        ["let _ = @ in ()"; "let g = fun () -> @ in let _ = g () in ()";
         "let rec l = fun i -> if i <= 3 then (let _ = @ in l (i + 1)) else () in l 0"]
        [""; "\nlet later () = f True 0"; "\nlet later () = f 0 True"; "\nlet later () = f True False";
         "\nlet later () = f 0 3"; "\nlet later () = f 3 3"];
    marks = "=r==r==r=====";
    known = [] };
  { name = "a direct requirement of a local function"; step = 5;
    programs = combine own_need
        ["if ? then () else need_pos k"; "if ? then need_pos k else ()";
         "if ? then () else (need_pos k; need_pos x)"; "if ? then need_pos k else need_pos (k + 1)";
         "if ? then need_pos k else need_pos (1 - k)"; "if ? then () else need_pos 3";
         "if ? then () else need_pos 0"; "if ? then k else (need_pos k; k)";
         "if ? then () else g (k - 1)"; "if ? then () else (need_pos k; g (k - 1))";
         "eif ? then 0 else (need_pos k; k)"; "match k with j when ? -> () | j -> need_pos j"]
        ["let rec g k = @ in ()"; "let rec g k = @ in let _ = g 3 in ()";
         "let rec g k = @ in let _ = g 0 in ()"; "let rec g k = @ in let _ = g x in ()";
         "let rec g k = if k <= 3 then (let _ = @ in ()) else () in ()";
         "let rec g k = @ in let rec h j = (let _ = g j in ()) in ()";
         "let rec g : ∀i[1 ≤ i]. Integer i → () = fun k -> (let _ = @ in ()) in ()"]
        ["let f x = "; "let f : ∀n. Integer n → () = fun x -> "];
    marks = "======rr=rr======rrr====r==r======";
    known = [] };
  { name = "an eif with a requirement"; step = 5;
    programs = combine own_need
        ["eif ? then (need_pos x; x) else 0"; "eif ? then 0 else (need_pos x; x)";
         "eif ? then (need_pos x; y) else 0"; "eif ? then (need_pos x; x) else (need_pos x; 0)";
         "eif ? then (need_pos x; x) else (need_pos y; y)";
         "eif ? then (need_pos x; need_pos y; x) else 0"; "eif ? then (need_pos x; x) else True";
         "eif ? then (need_pos x; ()) else ()";
         "eif ? then (need_pos x; x) else (eif y <= 0 then y else 0)"]
        ["let z = @ in ()"; "let g = fun () -> @ in let _ = g () in ()"; "@";
         "let z = @ in let _ = z in ()";
         "let rec h j = need_pos j in let z = (h x; @) in ()";
         "let rec l = fun i -> if i <= 3 then (let _ = @ in l (i + 1)) else () in l 0";
         "let z = @ in positive z"]
        ["let f x y = "; "let f x y = let w = x + y in "; "let f x y = let w = x + 0 in ";
         "let f : ∀n, m. Integer n → Integer m → () = fun x y -> "];
    marks = "=====-===-=-===--rr--r-rrr-rrrrrr-===-=-===--==--=-";
    known = [] };
]

let counted = "let f : ∀n. Integer n → () = fun x -> \
               let rec g k = if ? then (need_pos k; g (k - 1) + 1) else k in "

(* The programs of #1157 and their neighbours, each with a guard that types it
   or with none, and the claim that its report makes. *)
let missed =
  let package = "let y = eif b then x + 1 else x in " in
  [
    "let f x y = let rec g k m = if ? then g (k - 1) m + 1 else k + m in g x y",
    No_guard_needed;
    "let f : ∀n. Integer n → () = fun x -> let rec l = fun i -> (let g = fun () -> \
     if ? then need_pos x else () in let _ = g () in ()) in l 0", Suggests "1 <= x";
    written ^ package ^ "if ? then need_pos y else ()", Suggests "1 <= y";
    "let rec f : ∀n, i. Integer n → Integer i → Bool → () = fun n i b -> \
     let y = eif i + 1 <= n then i + 1 else i in if ? then f n y b else ()", No_guard_needed;
    "let f : ∀n. Integer n → () = fun x -> (if ? then need_pos x else ()); ()",
    Suggests "1 <= x";
    written ^ "(); (if ? then need_pos x else ())", Suggests "1 <= x";
    counted ^ "let rec h y = assert num 1 <= (g y); () in ()", Suggests "1 <= k";
    counted ^ "let rec h y = assert num 1 <= (g (y - 1)); () in ()", Suggests "1 <= k";
    counted ^ "let rec h y = assert num y <= (g x); () in ()", Suggests "1 <= k";
    counted ^ "let rec h y = assert num (g y) <= 0; () in ()", Suggests "1 <= k";
    counted ^ "let rec h y = assert num 1 <= y; assert num y <= (g 3); () in ()",
    Suggests "1 <= k";
    (* Inference without the branches gives a local or the definition a type at
       which no comparison is enough. A branch proposes one, and inference with
       it finds other types (#1201). The first arm of this [h] returns [0], but
       no call needs [h 1] to be 0. *)
    "let f x = let rec h = function y when y <= 0 && 0 <= y -> 0 | y -> y in \
     if ? then (need_pos x; need_pos (h 1)) else ()", Suggests "1 <= x";
    "let f x y = let rec g k m = if ? then (need_pos k; g (k - 1) m + 1) else k + m in g x y",
    Suggests "1 <= k";
    "let f x = match x with y when ? -> need_pos y | _ -> ()", Suggests "1 <= y";
    "let rec f x = if ? then (need_pos x; f (x - 1)) else 0", Suggests "1 <= x";
    (* The [else] branch proposes the opposite of what it needs. *)
    "let rec f : ∀n. Integer n → () = fun x -> \
     if ? then () else (need_pos x; f (x - 1))", Suggests "x <= 0";
    "let f x = if ? then x else (need_pos x; x)", Suggests "x <= 0";
    (* A branch's own definition says what its calls need (#1308). *)
    "let f x = let rec g k = if ? then (let rec h j = need_pos j in h k) else () in ()",
    Suggests_unneeded "1 <= k";
    "let f x = let rec g k = if ? then (let rec h j = need_pos j in h k) else () in g x",
    Suggests "1 <= k";
    "let f x = let rec g k = if ? then () else (let rec h j = need_pos j in h k) in ()",
    Suggests_unneeded "k <= 0";
    "let f x = let rec g = function | k when ? -> need_pos k | _ -> () in ()",
    Suggests_unneeded "1 <= k";
    "let f x = let rec g k = if ? then () else need_pos k in ()", Suggests_unneeded "k <= 0";
    (* Only inference can tell what this [eif] returns (#1385). *)
    "let f : ∀n. Integer n → () = fun x -> let y = eif ? then (need_pos x; x) else 0 in ()",
    Suggests "1 <= x";
    "let f x = let rec g k = if ? then (let rec h j = () in h k) else () in ()", No_guard_needed;
    "let f x = let rec g k = if ? then (let rec h j = need_pos j in h 3) else () in ()",
    No_guard_needed;
    (* The branch's own definition is a [fun], which one call types (#1386). *)
    "let f x = let rec g k = if ? then (let h = fun j -> need_pos j in h k) else () in ()",
    Suggests "1 <= k";
    "let f x = let rec g k = if ? then (let h = fun j -> need_pos j in h k) else () in g x",
    Suggests "1 <= k";
    (* No guard types these. *)
    "let f x = let rec h : ∀a. a → () = fun y -> let rec g k = if ? then need_pos y \
     else () in g y; () in h x; ()", No_guard_found;
    written ^ "if ? then need_pos 0 else ()", No_guard_found;
    written ^ "if ? then need_pos b else ()", No_guard_found;
    "let f : ∀a, n. a → Integer n → a = fun y x -> if ? then x else y", No_guard_found;
    curried "g (k - 1) m + 1" "m" "let _ = g x 1 in ()", No_guard_found;
  ]

(* A guard types each of these, and its report used to say that none was found.
   It may now say that the question is undecided. *)
let once_denied = [
  curried "g m k" "k" "let _ = g x 1 in ()", "k <= m && m <= k";
  (* Inference specializes the written type of [h]. *)
  "let f x = let rec h : ∀a[_]. a → () = fun y -> let rec g k = if ? then need_pos y \
   else () in g y; () in h x; ()", "1 <= y";
]

(* The report claims nothing here. An enclosing call holds the first guard and
   the program uses the second one's result. The next two call [h], so [g]
   must meet what [h] then requires. No argument of the other [h] meets all of
   its assertions, the last of which holds for every [m]. The three programs
   after those type with no single comparison that a branch proposes: with
   [1 <= x], inference would ask every caller for [1 <= y], or for a [y] that
   makes the results equal, or it finds a dead arm in [h]. The next one types
   with [1 <= w], but its later definition then does not, and no guard types the
   last one. *)
let unclaimed = [
  written ^ "need_pos ((if ? then need_pos x else ()); 1)";
  written ^ "let y = ((); (if ? then (need_pos x; 4) else 4)) in assert num y <= 3; ()";
  counted ^ "let rec h y = assert num 1 <= (g y); () in h 0";
  counted ^ "let rec h y = assert num y <= (g x); () in h 0";
  counted ^ "let rec h y = assert num 1 <= y; assert num y <= (g 0); () in ()";
  counted ^ "let rec h y = assert num 1 <= y; assert num (g y) <= 0; () in ()";
  counted ^ "let rec h y = assert num y <= 0; let rec j : ∀m. Integer m → () = fun z -> \
             assert num y <= z + (g 0); () in () in ()";
  counted ^ "let rec h y = let rec j : ∀m. Integer m → () = fun z -> \
             assert num (g y) <= z; () in () in ()";
  "let f x y = let rec h z = need_pos z in if ? then (need_pos x; h y) else ()";
  "let f x y = if ? then (need_pos x; y - 1) else x - 2";
  "let f x = let rec h j = j in if ? then (need_pos x; need_pos (h (x - 1))) else ()";
  "let f x y = let w = x + 0 in let z = eif ? then (need_pos w; y) else 0 in ()\n\
   let later () = f 1 True";
  "let f : ∀n. Integer n → () = fun x -> let y = eif ? then (need_pos x; x) else (need_pos x; 0) in ()";
]

(* The issues' own programs, and a correct neighbour of each. *)
let named = [
  "a correct report, which a fix must keep", [
    loop "g k" "x" "let _ = g x in ()", Holds No_guard_needed;
    loop "(need_pos k; g (k - 1))" "0" (local_precondition ^ "h 0"), Holds (Suggests "1 <= k");
    written ^ "let y = (if ? then (need_pos x; 4) else 4) in assert num y <= 4; ()", Holds (Suggests "1 <= x");
    written ^ closure "if ? then need_pos x else ()" ^ "if b then (g (); ()) else ()", Holds (Suggests "1 <= x");
    "let f : ∀n. Integer n → ∃k[0 ≤ k]. Integer k = fun x -> eif ? then x else 0", Holds (Suggests "0 <= x");
    (* No guard is needed here, and [when] takes no Boolean. *)
    written ^ "match b with _ when ? -> () | _ -> ()", Holds No_guard_needed;
  ];
  inner_index, [
    loop "g k" one_inner_if "let _ = g x in ()", No_claim;
    loop "g (k - 1)" nested_inner_ifs "let _ = g x in ()", No_claim;
    loop "(need_pos k; g (k - 1))" one_inner_if "let _ = g x in ()", No_claim;
  ];
  dead_arm, [
    written ^ "match (if ? then (need_pos x; 4) else 4) with y when y <= 3 -> () | _ -> ()",
    No_claim;
    written ^ "if b then (match (if ? then (need_pos x; 4) else 4) with y when y <= 3 -> () \
               | _ -> ()) else ()", No_claim;
  ];
  no_answer, List.map (fun source -> source, Gave_up No_guard_found) ill_typed;
  "#1156: inference rejects the abduced comparison, so the edit is withheld", [
    loop "(need_pos k; g (k - 1))" "0" (local_precondition ^ "h 1"), No_claim;
    written ^ "let _ = positive (if ? then x else 1) in ()", No_claim;
    written ^ "let y = (if ? then (need_pos x; 4) else 4) in assert num y <= 3; ()", No_claim;
    written ^ "assert num (if ? then (need_pos x; 4) else 4) <= 3; ()", No_claim;
  ];
]

(** {2 Cases} *)

let judge_all = HoleFillTest.judge_each ~raised:(fun msg -> Raised msg) judge

let entries p judged =
  List.filter_map (function
      | source, Some verdict when p verdict -> Some (source, verdict)
      | _ -> None) judged

let unconfirmed = entries (function Rejected _ | Gave_up _ | Raised _ -> true | _ -> false)
let timed_out = entries (function Timed_out _ -> true | _ -> false)

let known_entries family = List.concat_map snd family.known

let check_family family =
  let judged = judge_all (List.filteri (fun i _ -> i mod family.step = 0) family.programs) in
  HoleFillTest.check_fixed_run ~mark ~show:show_verdict ~marks:family.marks
    ~known:(known_entries family) ~found:(unconfirmed judged) judged

let sweep_variable = "INVARGENT_GUARD_SWEEP"
let rows_variable = "INVARGENT_GUARD_SWEEP_DIR"

let guard_sweep =
  { HoleFillTest.label = "Guard sweep"; variable = sweep_variable; log = None }

let suite_name = "GuardFill" and sweep_title = "#1158: wide sweep"
let sweep_case family = String.concat ":" [suite_name; sweep_title; family.name]
let guard_cases = List.map sweep_case families

let claim_of_verdict = function
  | Holds claim | Rejected claim | Gave_up claim | Timed_out (Some claim) -> Some claim
  | No_claim | Timed_out None | Raised _ -> None

let sweep_row (source, verdict) = [
  "program", Holes.json_string source;
  "mark", Holes.json_string (String.make 1 (mark verdict));
  "claim", Option.fold ~none:"null" ~some:(fun c -> Holes.json_string (show_claim c))
    (Option.bind verdict claim_of_verdict);
]

let sweep_family family =
  match Sys.getenv_opt sweep_variable with
  | None | Some "" ->
    skip_if true ("a wide sweep; set " ^ sweep_variable ^ "=1 to run it")
  | Some _ ->
    let judged = judge_all family.programs in
    HoleFillTest.write_rows ~variable:rows_variable ~case:family.name ~row:sweep_row judged;
    let count p = List.length (List.filter (fun (_, v) -> p v) judged) in
    let raised = count (function Some (Raised _) -> true | _ -> false) in
    Printf.printf "%s: %d programs, %d claims, %d confirmed\n%!" family.name
      (List.length judged)
      (count (fun v -> Option.bind v claim_of_verdict <> None))
      (count (function Some (Holds _) -> true | _ -> false));
    let listed = known_entries family @ List.concat_map snd named in
    let unlisted = List.filter (fun entry -> not (List.mem entry listed))
        (unconfirmed judged) in
    let timed_out = timed_out judged in
    HoleFillTest.log_finished guard_sweep
      { case = sweep_case family; drawn = List.length judged;
        judged = count Option.is_some - raised; again = 0; undecided = 0; raised;
        unlisted = List.length unlisted };
    let list title entries =
      HoleFillTest.list_entries ~show:show_verdict
        (Printf.sprintf "%d %s" (List.length entries) title) entries in
    let problems =
      list "unconfirmed claims that no list names" unlisted
      @ list "programs that reached the CPU limit" timed_out in
    if problems <> [] then assert_failure (String.concat "\n" problems)

let check_named (source, verdict) =
  let printer = function None -> "no report" | Some v -> show_verdict v in
  assert_equal ~msg:source ~printer (Some verdict) (judge source)

let check_missed () =
  List.iter (fun (source, claim) ->
      match claim_of source with
      | Some (Some (found, spliced)) ->
        assert_equal ~msg:source ~printer:show_claim claim found;
        assert_equal ~msg:source ~printer:show_verdict (Holds claim) (verdict_of claim spliced)
      | _ -> assert_failure ("no claim about " ^ source)) missed;
  List.iter (fun (source, guard) ->
      let claim = Suggests guard in
      assert_equal ~msg:guard ~printer:show_verdict (Holds claim)
        (verdict_of claim [TestFixtures.replace_all source ~sub:"?" ~by:guard]);
      match claim_of source with
      | Some (Some (No_guard_found, _)) -> assert_failure ("a guard types " ^ source)
      | _ -> ()) once_denied;
  List.iter (fun source ->
      match claim_of source with
      | Some None -> ()
      | Some (Some (claim, _)) -> assert_failure (show_claim claim ^ ": " ^ source)
      | None -> assert_failure ("no report for " ^ source)) unclaimed

(* Wrong claims about programs whose own reports are right. *)
let check_wrong_claims () =
  let source = written ^ "if ? then need_pos x else ()" in
  let expect claim guard verdict =
    assert_equal ~msg:guard ~printer:show_verdict verdict
      (verdict_of claim [TestFixtures.replace_all source ~sub:"?" ~by:guard]) in
  check_named (source, Holds (Suggests "1 <= x"));
  expect (Suggests "1 <= x") "1 <= x" (Holds (Suggests "1 <= x"));
  expect (Suggests "0 <= x") "0 <= x" (Rejected (Suggests "0 <= x"));
  expect (Suggests "x <= 1") "x <= 1" (Rejected (Suggests "x <= 1"));
  expect No_guard_needed (uninformative Terms.Guard_if) (Rejected No_guard_needed);
  expect No_guard_found "1 <= x" (Rejected No_guard_found);
  expect No_guard_found "0 <= x" (Holds No_guard_found);
  assert_equal ["a", Some "Not_found"; "b", Some "judged"]
    (HoleFillTest.judge_each ~raised:Fun.id
       (function "a" -> raise Not_found | _ -> Some "judged") ["a"; "b"]);
  (* The first program has two holes, so it stops the judge. *)
  let two = "let f = fun x -> ((if ? then 0 else 0), (if ? then 0 else 0))" in
  match judge_all [two; source] with
  | [_, Some (Raised msg); _, Some (Holds _)] ->
    assert_equal ~printer:Fun.id ("2 reports for " ^ two) msg
  | judged -> assert_failure (String.concat "\n" (List.map (fun (source, verdict) ->
      source ^ ": " ^ Option.fold ~none:"none" ~some:show_verdict verdict) judged))

let check_family_out_of_time () =
  let family = List.find (fun f -> f.name = "a guard that turns off an assertion goal") families in
  (* The third program of the fixed run is the only one whose report has a claim. *)
  let program = List.nth family.programs (2 * family.step) in
  let test marks () = check_family { family with programs = [program]; marks } in
  HoleFillTest.check_out_of_time ~program ~right:(test "=") ~wrong:(test "r")

let tests = suite_name >::: [
    "#1489: a program of a fixed run that runs out of time" >:: check_family_out_of_time;
    "#1158: a wrong claim is rejected" >:: check_wrong_claims;
    "#1157: programs whose guard a report missed" >:: check_missed;
    "#1158: the issues' programs" >::: List.map (fun (cause, entries) ->
        cause >:: (fun () -> List.iter check_named entries)) named;
    "#1158: fixed run" >::: List.map (fun family ->
        family.name >:: (fun () -> check_family family)) families;
    sweep_title >::: List.map (fun family ->
        family.name >:: (fun () -> HoleFillTest.in_sweep (fun () -> sweep_family family)))
        families;
  ]
