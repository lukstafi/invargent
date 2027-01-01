(** Permanent native runtime wiring for {!Invargent_search} (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open Terms
open Invargent_search

(* Compile-time proof that [NumLogic] implements the kept numeric primitives
   signature as it stands, with no wrapper. *)
module _ : Sort.NUM = NumLogic

let strategy_of_num = function
  | NumEnv.Unsplit_retry -> Strategy.unsplit_retry
  | Fixed_for_retry -> Strategy.fixed_for_retry
  | Keep_discarded_retry -> Strategy.keep_discarded_retry
  | Hidden_witness_bounds -> Strategy.hidden_witness_bounds
  | Recover_caller -> Strategy.recover_caller
  | Supplier_pass -> Strategy.supplier_pass

let trace_retry_mode = function
  | NumEnv.Direct -> Trace.Direct
  | Const_global -> Trace.Const_global
  | Const_local -> Trace.Const_local

let trace_split_mode = function
  | NumEnv.Unsplit -> Trace.Unsplit
  | Split -> Trace.Split
  | Unsplit_fallback -> Trace.Unsplit_fallback

let emit_num_event = function
  | NumEnv.Abd { iter_no; site; retry; split; kept_dead; round_int; retry_budget } ->
    Trace.num_abd ~iter_no ~site ~retry:(trace_retry_mode retry)
      ~split:(trace_split_mode split) ~kept_dead ~round_int ?retry_budget ()
  | NumEnv.Limit { check; used; limit } ->
    Trace.num_limit check used limit
  | NumEnv.Retry { kind; used; limit; exhausted } ->
    Trace.num_retry ~active_work:GuardBudget.active_guard_work ~kind ~used ~limit ~exhausted
  | NumEnv.Neg { iter_no; site; stage; live; dead; kept; dropped } ->
    if Trace.enabled () then
      Trace.neg_num ~iter_no ~site ~stage ~live ~dead
        ~kept:(pr_to_str NumDefs.pr_formula kept)
        ~dropped:(pr_to_str NumDefs.pr_formula dropped)
  | NumEnv.Proved { iter_no; site; goals } ->
    if Trace.enabled () then
      Trace.num_proved ~iter_no ~site ~goals:(pr_to_str NumDefs.pr_formula goals)
  | NumEnv.Witness_order { source; displaced } ->
    if Trace.enabled () then
      Trace.emit ("TRACE num_abd witness-order source=[" ^ Aux.one_line source ^
                  "] displaced=[" ^ Aux.one_line displaced ^ "]")

let num_env () : NumEnv.t =
  let guard =
    Option.map (fun (b : GuardBudget.guard_hooks) : NumEnv.guard_hooks -> {
        spend_work = b.spend_work;
        separator_limit = b.separator_limit;
        separator_skip = b.separator_skip;
        projection_exhausted = b.projection_exhausted;
        push_probe = (fun s -> b.push_probe (strategy_of_num s));
        pop_probe = b.pop_probe;
      }) (GuardBudget.active_guard_hooks ()) in
  {
    knobs = {
      abd_rotations = !SearchConfig.num_abd_rotations;
      abd_prune_at = !SearchConfig.num_abd_prune_at;
      abd_timeout_count = !GuardBudget.abd_timeout_count;
      abd_candidates_count = !SearchConfig.num_abd_candidates_count;
      search_max_rows = !GuardBudget.search_max_rows;
      abd_fail_timeout_count = !SearchConfig.num_abd_fail_timeout_count;
      disjelim_rotations = !SearchConfig.disjelim_rotations;
      strong_int_pruning = !SearchConfig.strong_int_pruning;
      subopti_of_cst = !SearchConfig.subopti_of_cst;
      revert_csts = !SearchConfig.revert_csts;
      discard_penalty = !SearchConfig.discard_penalty;
      more_general = !SearchConfig.num_more_general;
      affine_penalty = !SearchConfig.affine_penalty;
      reward_constrn = !SearchConfig.reward_constrn;
      complexity_penalty = !SearchConfig.complexity_penalty;
      nonparam_vars_penalty = !SearchConfig.nonparam_vars_penalty;
      prefer_bound_to_local = !SearchConfig.prefer_bound_to_local;
      prefer_bound_to_outer = !SearchConfig.prefer_bound_to_outer;
      only_off_by_1 = !SearchConfig.only_off_by_1;
      concl_abd_penalty = !SearchConfig.concl_abd_penalty;
      complexity_scale = !SearchConfig.complexity_scale;
      max_opti_postcond = !SearchConfig.max_opti_postcond;
      max_subopti_postcond = !SearchConfig.max_subopti_postcond;
      drop_csts = !SearchConfig.drop_csts;
      no_num_abduction = !SearchConfig.no_num_abduction;
      force_nodeadcode = !Defs.force_nodeadcode;
    };
    fits = {
      affine = !Proposer.affine_search;
      joint = !Proposer.joint_search;
      guard = !Proposer.guard_choice;
    };
    guard;
    strategy_enabled = (fun s -> Strategy.is_enabled (strategy_of_num s));
    strategy_on = (fun s -> Strategy.on (strategy_of_num s));
    strategy_mark = (fun s -> Strategy.mark (strategy_of_num s));
    traced = Trace.enabled;
    on_event = emit_num_event;
    count_charge = GuardBudget.count_charge;
    on_validate = None;
    on_region = None;
    reducer_stats = !SearchConfig.reducer_stats;
    quietly = {
      NumEnv.quietly = fun f -> fst (Trace.capture ~search:false ~answers:false f)
    };
  }

module Native_num_sort =
  NumSort.Make (NumLogic) (struct let env = num_env end)

(* Compile-time proof that the native numeric sort satisfies [Sort.S]. *)
module _ : Sort.S = Native_num_sort

module Native_order_sort = OrderSort.Make (struct
    let poset = OrderDefs.current_order
  end)

module Native_lattice_sort = LatticeSort.Make (struct
    let poset = LatticeDefs.current_lattice
  end)

(* Order [Num; Order; Lattice] is load-bearing: it matches the blamed-sort
   priority in negative-clause checking and atom ordering in simplification,
   convergence, and [Infer.separate_subst]. *)
module Native_sorts = struct
  let sorts : Sort.packed list = [
    Sort.Sort (module Native_num_sort);
    Sort.Sort (module Native_order_sort);
    Sort.Sort (module Native_lattice_sort);
  ]
end

let native_sorts = Native_sorts.sorts

module Phantom_family = struct
  let phantom_family name =
    Option.value ~default:[] (Hashtbl.find_opt Infer.phantom_enumeration name)
end

module Host = TermHost.Make (Native_sorts) (Phantom_family)

let trace_joint_stop (stop : JointAbd.stop) =
  if Trace.enabled () then
    let limit =
      if stop.limit = max_int then "unbounded"
      else string_of_int stop.limit in
    Trace.emit (Printf.sprintf "TRACE joint sort=%s fails=%d limit=%s probe=%s"
                  (sort_str stop.sort) stop.fails limit
                  (match stop.probe with
                   | JointAbd.Resolved -> "resolved"
                   | Inconclusive -> "inconclusive"
                   | Not_run -> "not-run"))

let sort_negatives_after_of_globals () =
  let n = !SearchConfig.num_neg_since in
  if !OCaml.drop_assert_false || n = max_int then n else n + 1

let earlier_guard_schedule (settings : Settings.t) : Settings.t option =
  let base = !SearchConfig.num_neg_since in
  if not !OCaml.drop_assert_false
     && base >= 0 && base <> max_int
     && settings.sort_negatives_after = base + 1
  then Some { settings with sort_negatives_after = base }
  else None

let linked_packages (settings : Settings.t) : Settings.t =
  { settings with link_packages = true }

let trace_solve_end = Trace.solve_end ~active_work:GuardBudget.active_guard_work

let settings_of_globals () : Settings.t = {
  term_abd_steps = !SearchConfig.term_abd_timeout;
  term_abd_fails = !SearchConfig.term_abd_fail;
  order_abd_steps = !SearchConfig.order_abd_timeout;
  order_abd_fails = !SearchConfig.order_abd_fail;
  on_joint_stop = trace_joint_stop;
  on_solve_begin = Trace.solve_begin;
  on_pass = Trace.pass;
  on_premise_visit = (fun () -> ());
  answers_traced = Trace.answers_enabled;
  on_answer = (fun ~round ~kind pred_id text ->
      let kind = match kind with
        | Settings.Pre -> Trace.Pre
        | Settings.Post -> Trace.Post in
      Trace.answer ~iter_no:round ~kind pred_id text);
  on_solve_end = trace_solve_end;
  more_general = !SearchConfig.term_more_general;
  richer_answers = !SearchConfig.richer_answers;
  prefer_guess = !SearchConfig.prefer_guess;
  revert_cst = !SearchConfig.revert_cst;
  guess_eqs_nonvar = !SearchConfig.guess_eqs_nonvar;
  neg_before_abd = !SearchConfig.neg_before_abd;
  more_existential = !SearchConfig.more_existential;
  (* In issue2 the extra pass lets eval relate input and output lengths
     before excluding (LNil, Var). Otherwise it requires a nonempty result. *)
  sort_negatives_after = sort_negatives_after_of_globals ();
  guessing = SearchConfig.disj_step.(4) - SearchConfig.disj_step.(2);
  before_forcing = SearchConfig.disj_step.(3) - SearchConfig.disj_step.(2);
  widen_on_event = Option.is_none !SearchConfig.convergence_step;
  widen_after = Option.value !SearchConfig.convergence_step ~default:SearchConfig.disj_step.(5);
  budget = !SearchConfig.iterations_timeout;
  use_prior_discards = !SearchConfig.use_prior_discards;
  check_negatives = !SearchConfig.neg_constrns;
  pure_lattice_bypass = !SearchConfig.pure_lattice_budget_bypass;
  nodeadcode = !Defs.nodeadcode;
  link_packages = false;
  arm_parameters = true;
  supplier_pass = (fun () -> Strategy.is_enabled Strategy.supplier_pass);
  hidden_extremum_rows = max 20_000 !GuardBudget.search_max_rows;
  integer_witnesses = (fun ~facts ~inner clauses ->
      let atom a = Terms.A (Num_atom a) in
      Contract.has_witnesses ~facts:(List.map atom facts) ~chosen:VarSet.empty ~inner
        ~later:VarSet.empty
        (List.map (fun (prem, a) -> List.map atom prem, atom a) clauses));
}
