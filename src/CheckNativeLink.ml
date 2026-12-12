(* Native-only link and smoke test (#349).

   Links only the permanent libraries ([invargent_shared], [invargent_infer],
   [invargent_search], [invargent_native]) with no dependency on
   [invargent_old_search] or [invargent_driver]. Parses, infers, checks with
   z3, and renders interface and OCaml output in memory for a program that
   exercises numeric, order, lattice, rigid written-scheme contracts, and
   cyclic-value inference together. *)

let program_src = {|
order Public ≤ Internal ≤ Secret
lattice Read, Write, Admin

datatype Level : order
datacons LPublic : Level Public
datacons LInternal : Level Internal
datacons LSecret : Level Secret

datatype Cap : lattice
datacons CRead : Cap Read
datacons CWrite : Cap Write
datacons CBoth : ∀e, f. Cap e * Cap f ⟶ Cap (e ⊔ f)

datatype Request : order * lattice * int
datacons Req : ∀o, e, n[0 ≤ n]. Level o * Cap e * Integer n ⟶ Request (o, e, n)

external let dispatch :
  ∀o, e, n[Internal ≤ o ∧ Read ⊔ Write ≤ e ∧ 1 ≤ n].
  Request (o, e, n) → Bool = "fun _ -> true"

let submit = fun lvl cap count -> dispatch (Req (lvl, cap, count))

let check_req :
  ∀o, e, n[Internal ≤ o ∧ Read ⊔ Write ≤ e ∧ 1 ≤ n].
  Level o → Cap e → Integer n → Bool =
  fun lvl cap count -> dispatch (Req (lvl, cap, count))

let ok = submit LSecret (CBoth (CRead, CWrite)) 2
let ok_boundary = submit LInternal (CBoth (CRead, CWrite)) 1

datatype Loop : int
datacons Step : ∀n[0 ≤ n]. Loop (n + 1) ⟶ Loop n
let rec loop = Step loop
|}

let bad_contract_src = {|
external let need_pos : ∀n[1 ≤ n]. Integer n → Bool = "fun _ -> true"
let bad : ∀n[0 ≤ n]. Integer n → Bool = fun x -> need_pos x
|}

let contains haystack needle =
  let hlen = String.length haystack and nlen = String.length needle in
  let rec loop i =
    if i + nlen > hlen then false
    else if String.sub haystack i nlen = needle then true
    else loop (i + 1) in
  loop 0

let () =
  (match Sys.getenv_opt "INVARGENT_CHECK_TIMEOUT_MS" with
   | Some s ->
     (match int_of_string_opt s with
      | Some ms -> Checker.timeout_ms := ms
      | None -> ())
   | None -> ());
  let cli, _ = Driver.cli_options () in
  let has_flag f = List.exists (fun ((k, _, _), _) -> k = f) cli in
  if not (has_flag "-num_search_rows" && has_flag "-guard_abduction_work") then (
    prerr_endline "CheckNativeLink: missing permanent budget flags in Driver.cli_options";
    exit 1);
  if has_flag "-old_search" || has_flag "-new_search" then (
    prerr_endline "CheckNativeLink: Driver.cli_options must not declare temporary search-selection flags";
    exit 1);
  Terms.reset_state ();
  Infer.reset_state ();
  Defs.current_file_name := "<native-link>";
  let parsed = Driver.parse (Lexing.from_string program_src) in
  let normalized = Infer.normalize_program parsed in
  if not (Cycles.program_has_direct_cycle normalized) then (
    prerr_endline "CheckNativeLink: expected direct cycle detection on Loop/loop";
    exit 1);
  let _, annot = Driver.infer ~check:true normalized in
  let sig_text = Format.asprintf "%a" Terms.pr_signature annot in
  let ml_text =
    Format.asprintf "%a" (OCaml.pr_ml ~funtys:false ~lettys:false) annot in
  let val_block prefix =
    let lines = String.split_on_char '\n' sig_text in
    let rec find = function
      | [] -> None
      | line :: rest when String.starts_with ~prefix line ->
        let rec take acc = function
          | l :: ls when l <> "" && (l.[0] = ' ' || l.[0] = '\t') ->
            take (l :: acc) ls
          | _ -> String.concat "\n" (List.rev acc) in
        Some (take [line] rest)
      | _ :: rest -> find rest in
    find lines in
  let check_val prefix tokens =
    match val_block prefix with
    | None ->
      Printf.eprintf "CheckNativeLink: missing %S in inferred signature:\n%s\n"
        prefix sig_text;
      exit 1
    | Some block ->
      List.iter (fun tok ->
          if not (contains block tok) then (
            Printf.eprintf "CheckNativeLink: missing %S in %S block:\n%s\n"
              tok prefix block;
            exit 1))
        tokens in
  check_val "val submit :" ["Internal ≤"; "Read ≤"; "Write ≤"; "1 ≤"];
  check_val "val check_req :" ["Internal ≤"; "Read ⊔ Write ≤"; "1 ≤"];
  check_val "val ok :" ["Bool"];
  check_val "val ok_boundary :" ["Bool"];
  check_val "val loop :" ["0 ≤"; "Loop"];
  List.iter (fun tok ->
      if not (contains ml_text tok) then (
        Printf.eprintf "CheckNativeLink: missing %S in generated OCaml:\n%s\n"
          tok ml_text;
        exit 1))
    ["let submit"; "let check_req"; "let ok"; "let ok_boundary"; "let rec loop"];
  (* Negative contract control: rigid written scheme missing [1 ≤ n] is refused. *)
  Terms.reset_state ();
  Infer.reset_state ();
  Defs.current_file_name := "<native-link-bad>";
  let bad_parsed = Driver.parse (Lexing.from_string bad_contract_src) in
  match Driver.infer ~check:true (Infer.normalize_program bad_parsed) with
  | _ ->
    prerr_endline "CheckNativeLink: expected rigid contract refusal on bad_contract_src";
    exit 1
  | exception Defs.Report_toplevel (msg, _) ->
    if not (contains msg "1 ≤") then (
      Printf.eprintf "CheckNativeLink: unexpected refusal message: %s\n" msg;
      exit 1)
