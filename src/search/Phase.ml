(** Named search phases and their single transition function.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

type supplier_state =
  | Untried
  | Now
  | Tried

type heuristics = {
  guessing_left : int;
  before_forcing : int;
  drop_crossparams : bool;
}

type stage =
  | No_postconditions
  | Nonrecursive_branches
  | Strengthening of {
      slack : int;
      after_initial : bool;
    }
  | Restart_base of {
      slack : int;
    }
  | Widening of {
      slack : int;
    }

type measure = {
  least_atoms : int option;
  rounds_left : int;
}

type t = {
  before_sort_negatives : int;
  stage : stage;
  heuristics : heuristics;
  supplier : supplier_state;
  measure : measure;
  elapsed : int;
  entries : int;
}

type facts = {
  sort_negatives : bool;
  dissociate : bool;
  postconditions : bool;
  num_postconditions : bool;
  initial : bool;
  after_initial : bool;
  drop_crossparams : bool;
  check_negatives : bool;
  forcing : bool;
  guess : bool;
  widen : bool;
  recover_caps : bool;
  can_try_supplier : bool;
  check_recursive_guards : bool;
  is_prologue_keep_sol : bool;
  is_restart : bool;
}

type events = {
  input_atoms : int;
  output_atoms : int;
  ready_to_widen : bool;
  postcond_restarted : bool;
  request_supplier : bool;
  pure_finite_progress : bool;
  prologue_finished : bool;
}

let initial (settings : Settings.t) = {
  stage = No_postconditions;
  before_sort_negatives = max 0 settings.sort_negatives_after;
  heuristics = {
    guessing_left = settings.guessing;
    before_forcing = settings.before_forcing;
    drop_crossparams = true;
  };
  supplier = Untried;
  measure = { least_atoms = None; rounds_left = max 0 settings.budget };
  elapsed = 0;
  entries = 1;
}

let facts st =
  let h = st.heuristics in
  match st.stage with
  | No_postconditions -> {
      sort_negatives = st.before_sort_negatives = 0;
      dissociate = true;
      postconditions = false;
      num_postconditions = false;
      initial = true;
      after_initial = true;
      drop_crossparams = false;
      check_negatives = false;
      forcing = false;
      guess = true;
      widen = false;
      recover_caps = false;
      can_try_supplier = false;
      check_recursive_guards = false;
      is_prologue_keep_sol = false;
      is_restart = false;
    }
  | Nonrecursive_branches -> {
      sort_negatives = st.before_sort_negatives = 0;
      dissociate = false;
      postconditions = true;
      num_postconditions = true;
      initial = true;
      after_initial = true;
      drop_crossparams = false;
      check_negatives = false;
      forcing = false;
      guess = true;
      widen = false;
      recover_caps = false;
      can_try_supplier = false;
      check_recursive_guards = true;
      is_prologue_keep_sol = true;
      is_restart = false;
    }
  | Strengthening { slack; after_initial } -> {
      sort_negatives = st.before_sort_negatives = 0;
      dissociate = false;
      postconditions = true;
      num_postconditions = true;
      initial = false;
      after_initial;
      drop_crossparams = h.drop_crossparams;
      check_negatives = true;
      forcing = h.before_forcing <= 0;
      guess = h.guessing_left > 0;
      widen = false;
      recover_caps = false;
      can_try_supplier = (st.supplier = Untried && slack <= 0);
      check_recursive_guards = false;
      is_prologue_keep_sol = false;
      is_restart = false;
    }
  | Restart_base _ -> {
      sort_negatives = st.before_sort_negatives = 0;
      dissociate = false;
      postconditions = true;
      num_postconditions = true;
      initial = true;
      after_initial = false;
      drop_crossparams = h.drop_crossparams;
      check_negatives = true;
      forcing = h.before_forcing <= 0;
      guess = h.guessing_left > 0;
      widen = false;
      recover_caps = false;
      can_try_supplier = false;
      check_recursive_guards = false;
      is_prologue_keep_sol = false;
      is_restart = true;
    }
  | Widening _ -> {
      sort_negatives = st.before_sort_negatives = 0;
      dissociate = false;
      postconditions = true;
      num_postconditions = true;
      initial = false;
      after_initial = false;
      drop_crossparams = h.drop_crossparams;
      check_negatives = true;
      forcing = h.before_forcing <= 0;
      guess = h.guessing_left > 0;
      widen = true;
      recover_caps = (st.supplier = Now);
      can_try_supplier = (st.supplier = Untried);
      check_recursive_guards = false;
      is_prologue_keep_sol = false;
      is_restart = false;
    }

let advance_heuristics h = {
  guessing_left = max 0 (h.guessing_left - 1);
  before_forcing = max 0 (h.before_forcing - 1);
  drop_crossparams = false;
}

let next_supplier supplier ~request_supplier =
  match supplier with
  | Now -> Tried
  | Untried when request_supplier -> Now
  | Untried -> Untried
  | Tried -> Tried

(* A restart at or past the widening threshold moves it to [2 * k + 1],
   where [k = elapsed + 1] is the next pass. That leaves [k + 1] passes
   of slack unless the new threshold overflows. *)
let restart_slack ~elapsed slack =
  if slack <= 0 then
    let next_pass = elapsed + 1 in
    if next_pass > (max_int - 1) / 2 then max_int
    else next_pass + 1
  else slack - 1

let spend m = { m with rounds_left = max 0 (m.rounds_left - 1) }

let observe_input st input_atoms =
  match st.stage with
  | Widening _ ->
    let least = match st.measure.least_atoms with
      | None -> input_atoms
      | Some n -> min n input_atoms in
    { st with measure = { st.measure with least_atoms = Some least } }
  | _ -> st

(* Caller demands can grow an answer after widening. Only a new low
   earns credit, even on a retry or after a restart. *)
let observe (settings : Settings.t) st events =
  let m = (observe_input st events.input_atoms).measure in
  match st.stage, m.least_atoms with
  | Widening _, Some least when events.output_atoms < least ->
    (* The CLI refuses a negative value for either setting, but a caller of the
       search can still pass one. Clamp before subtracting. *)
    let allowance = max 0 (max 0 settings.budget - max 0 settings.widen_after) in
    { least_atoms = Some events.output_atoms; rounds_left = allowance }, allowance > 0
  | _ -> m, false

let tick_counters st =
  st.elapsed + 1,
  st.entries + 1,
  max 0 (st.before_sort_negatives - 1)

type transition = {
  next_phase : t;
  retry_phase : t;
  refilled : bool;
}

(* A retry after a jump must return to the last strengthening pass.
   Charge the intervening rounds, but count only actual loop entries.
   Keep the fresh window after a widening restart intact. *)
let last_strengthening st =
  match st.stage with
  | Strengthening { slack; after_initial = false }
    when slack > 1 && st.measure.least_atoms = None &&
         st.measure.rounds_left >= slack && slack <= max_int - st.elapsed ->
    let skip = slack - 1 in
    let last = {
      st with
      stage = Strengthening { slack = 1; after_initial = false };
      elapsed = st.elapsed + skip;
      before_sort_negatives = max 0 (st.before_sort_negatives - skip);
      measure = { st.measure with rounds_left = st.measure.rounds_left - skip };
    } in
    (* Once forcing has started and guessing has stopped, only the
       negative-guard countdown can still change the work of a pass. *)
    let f = facts st in
    if f.forcing && not f.guess && f.sort_negatives = (facts last).sort_negatives
    then last else st
  | _ -> st

let next (settings : Settings.t) st events =
  let st =
    if settings.widen_on_event && events.ready_to_widen && not events.postcond_restarted
    then last_strengthening st else st in
  let measure, refilled = observe settings st events in
  let can_continue =
    measure.rounds_left > 0
    || events.pure_finite_progress
    || (events.prologue_finished && st.stage = Nonrecursive_branches
        && st.entries <= 2) in
  if not can_continue then None
  else
    let elapsed, entries, before_sort_negatives =
      tick_counters st in
    let supplier =
      next_supplier st.supplier ~request_supplier:events.request_supplier in
    let stage, heuristics =
      match st.stage with
      | No_postconditions ->
        Nonrecursive_branches, st.heuristics
      | Nonrecursive_branches ->
        let slack = settings.widen_after - 2 in
        Strengthening { slack; after_initial = true }, st.heuristics
      | Strengthening { slack; _ } ->
        let heuristics = advance_heuristics st.heuristics in
        if events.postcond_restarted then
          Restart_base { slack = restart_slack ~elapsed:st.elapsed slack },
          heuristics
        else
          let slack' = slack - 1 in
          if slack' > 0 then
            Strengthening { slack = slack'; after_initial = false }, heuristics
          else
            Widening { slack = slack' }, heuristics
      | Restart_base { slack } ->
        let heuristics = advance_heuristics st.heuristics in
        if events.postcond_restarted then
          Restart_base { slack = restart_slack ~elapsed:st.elapsed slack },
          heuristics
        else
          Strengthening { slack = slack - 1; after_initial = true }, heuristics
      | Widening { slack } ->
        let heuristics = advance_heuristics st.heuristics in
        if events.postcond_restarted then
          Restart_base { slack = restart_slack ~elapsed:st.elapsed slack },
          heuristics
        else
          Widening { slack = slack - 1 }, heuristics in
    let next_phase = { before_sort_negatives; stage; heuristics; supplier;
                       measure = spend measure; elapsed; entries } in
    Some { next_phase; retry_phase = st; refilled }

let settled st events =
  let h = st.heuristics in
  st.before_sort_negatives = 0
  && h.guessing_left <= 0 && h.before_forcing <= 0 && not h.drop_crossparams
  && st.supplier <> Now && not events.request_supplier
  && match st.stage with
  | Widening _ -> not events.postcond_restarted
  | Restart_base _ -> events.postcond_restarted
  | No_postconditions | Nonrecursive_branches | Strengthening _ -> false

let retry ~allow_finite_retry st ~after_failure =
  if after_failure.measure.rounds_left <= 0 && not allow_finite_retry then None
  else
    Some {
      st with
      measure = spend after_failure.measure;
      entries = after_failure.entries + 1;
    }

let with_rounds rounds_left st = { st with measure = { st.measure with rounds_left } }

let set_aside kept st = with_rounds (st.measure.rounds_left - kept) st

let give_back kept st =
  with_rounds (kept + min st.measure.rounds_left (max_int - kept)) st

let charge st ~after = { st with measure = after.measure; entries = after.entries }

let resume (settings : Settings.t) st =
  (match st.stage with
   | No_postconditions | Nonrecursive_branches | Restart_base _ ->
     invalid_arg "Phase.resume: cannot resume an initial or restart stage"
   | Strengthening _ | Widening _ -> ());
  if st.measure.rounds_left <= 0 then None
  else
    let elapsed, entries, before_sort_negatives =
      tick_counters st in
    let slack = settings.widen_after - elapsed in
    let stage =
      if slack > 0 then Strengthening { slack; after_initial = false }
      else Widening { slack } in
    Some {
      before_sort_negatives;
      stage;
      heuristics = advance_heuristics st.heuristics;
      supplier = Untried;
      measure = spend st.measure;
      elapsed;
      entries;
    }
