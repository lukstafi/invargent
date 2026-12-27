(** Explicit runtime environment and per-invocation context for the native
    numeric sort ({!NumSort}, #349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open NumDefs

type knobs = {
  abd_rotations : int;
  abd_prune_at : int;
  abd_timeout_count : int;
  abd_candidates_count : int;
  search_max_rows : int;
  abd_fail_timeout_count : int;
  disjelim_rotations : int;
  strong_int_pruning : bool;
  subopti_of_cst : [`No_sides | `Left_side | `Both_sides];
  revert_csts : bool;
  discard_penalty : int;
  more_general : bool;
  affine_penalty : int;
  reward_constrn : int;
  complexity_penalty : float;
  nonparam_vars_penalty : int;
  prefer_bound_to_local : bool;
  prefer_bound_to_outer : bool;
  only_off_by_1 : bool;
  concl_abd_penalty : int;
  complexity_scale : [`LinThres of float * float | `Pow of float];
  max_opti_postcond : int;
  max_subopti_postcond : int;
  drop_csts : bool;
  no_num_abduction : bool;
  force_nodeadcode : bool;
}

let default_knobs = {
  abd_rotations = 3;
  abd_prune_at = 6;
  abd_timeout_count = 1000;
  abd_candidates_count = 100_000;
  search_max_rows = 8_192;
  abd_fail_timeout_count = 20;
  disjelim_rotations = 3;
  strong_int_pruning = false;
  subopti_of_cst = `No_sides;
  revert_csts = true;
  discard_penalty = 2;
  more_general = false;
  affine_penalty = 3;
  reward_constrn = 2;
  complexity_penalty = 2.5;
  nonparam_vars_penalty = 6;
  prefer_bound_to_local = false;
  prefer_bound_to_outer = false;
  only_off_by_1 = false;
  concl_abd_penalty = 4;
  complexity_scale = `LinThres (2.0, 2.0);
  max_opti_postcond = 5;
  max_subopti_postcond = 5;
  drop_csts = true;
  no_num_abduction = false;
  force_nodeadcode = false;
}

type strategy =
  | Unsplit_retry
  | Fixed_for_retry
  | Keep_discarded_retry
  | Hidden_witness_bounds
  | Recover_caller
  | Supplier_pass

type guard_hooks = {
  spend_work : guard_work_kind -> int -> unit;
  separator_limit : unit -> unit;
  separator_skip : unit -> bool;
  projection_exhausted : unit -> unit;
  push_probe : strategy -> unit;
  pop_probe : unit -> unit;
}

type retry_mode = Direct | Const_global | Const_local
type split_mode = Unsplit | Split | Unsplit_fallback
type validate_query_kind = Validate_prem | Validate_concl | Validate_live

type solve_input = {
  state : NumLogic.num_solution;
  eqn : NumLogic.w list;
  ineqn : NumLogic.w list;
  cmp_v : Defs.var_name -> Defs.var_name -> int;
}

type validate_solve = {
  kind : validate_query_kind;
  hit : bool;
  rows : int;
  guarded : bool;
  joined : bool;
  input : solve_input;
}

type region_solve = {
  branch : int;
  preserved : Defs.VarSet.t;
  allow_premise_row : NumLogic.w -> bool;
  input : solve_input;
}

type event =
  | Abd of {
      iter_no : int;
      site : string option;
      retry : retry_mode;
      split : split_mode;
      kept_dead : bool;
      round_int : bool;
      retry_budget : (int * int) option;
    }
  | Limit of { check : string; used : int; limit : int }
  | Retry of { kind : string; used : int; limit : int; exhausted : bool }
  | Neg of {
      iter_no : int;
      site : string option;
      stage : string;
      live : int;
      dead : int;
      kept : formula;
      dropped : formula;
    }
  | Proved of { iter_no : int; site : string option; goals : formula }
  | Witness_order of { source : string; displaced : string }

type quietly = { quietly : 'a. (unit -> 'a) -> 'a }

type t = {
  knobs : knobs;
  fits : fits;
  guard : guard_hooks option;
  strategy_enabled : strategy -> bool;
  strategy_on : strategy -> bool;
  strategy_mark : strategy -> unit;
  traced : unit -> bool;
  on_event : event -> unit;
  count_charge : int -> unit;
  on_validate : (validate_solve -> unit) option;
  on_region : (region_solve -> unit) option;
  reducer_stats : NumLinear.lp_reduce_stats option;
  quietly : quietly;
}

let default_env = {
  knobs = default_knobs;
  fits = ordinary_fits;
  guard = None;
  strategy_enabled = (fun _ -> true);
  strategy_on = (fun _ -> true);
  strategy_mark = ignore;
  traced = (fun () -> false);
  on_event = ignore;
  count_charge = ignore;
  on_validate = None;
  on_region = None;
  reducer_stats = None;
  quietly = { quietly = fun f -> f () };
}

let strategy_on env s = env.strategy_on s
let strategy_mark env s = env.strategy_mark s

let use_fit = function
  | Ordinary -> false
  | Observe seen -> seen := Possible; false
  | Recover -> true

let use_affine_fit env = use_fit env.fits.affine
let use_joint_fit env = use_fit env.fits.joint
let use_guard_fit env = use_fit env.fits.guard

let counted_row_charge ?on_limit env limit =
  let charge = NumLogic.row_charge ?on_limit (Some limit) in
  fun n -> charge n; env.count_charge n

let traced_row_charge env check =
  let limit = env.knobs.search_max_rows in
  counted_row_charge env limit
    ~on_limit:(fun used -> env.on_event (Limit { check; used; limit }))

let charge_guard_rows env ?(kind = Guard_other_rows) rows =
  match env.guard with
  | None -> rows
  | Some budget ->
    let spend = budget.spend_work kind in
    fun n -> rows n; spend n

let search_row_charge env check =
  charge_guard_rows env (traced_row_charge env check)

let validate_row_charge env check =
  charge_guard_rows env ~kind:Guard_validate (traced_row_charge env check)

let raise_case_split_limit loc =
  raise (Terms.NoAnswer (Num_sort, NumLogic.case_split_limit_msg, None, loc))

let case_split env check ~cmp_v ~intro_cho_ineq optis suboptis =
  try
    NumLogic.choices ~cost:NumLogic.choice_expansion_cost
      ~charge:(traced_row_charge env check)
      ~cmp_v ~intro_cho_ineq optis suboptis
  with NumLogic.Projection_limit Rows ->
    let loc = List.fold_left (fun lc ((_, _, a), (_, _, b)) ->
        loc_union lc (loc_union a b)) dummy_loc (optis @ suboptis) in
    raise_case_split_limit loc

let search_implies env ?round_int check ~cmp_v ~cmp_w uni_v
    eqs ineqs optis suboptis ce ci co cs =
  NumLogic.implies ?round_int ~charge:(search_row_charge env check)
    ~cmp_v ~cmp_w uni_v eqs ineqs optis suboptis ce ci co cs

let with_guard_probe env s f =
  match env.guard with
  | None -> f ()
  | Some budget ->
    budget.push_probe s;
    Fun.protect ~finally:budget.pop_probe f

type retry_pool = { limit : int; mutable remaining : int }

exception Retry_exhausted
exception Candidates_exhausted

type flags = {
  mutable deadcode : bool;
  mutable num_timeout : bool;
  mutable num_candidates : bool;
  mutable num_fail : bool;
}

type ctx = {
  env : t;
  nodeadcode : bool;
  under_contract : bool;
  flags : flags;
  mutable retry : retry_pool option;
}

type saved_flags = {
  deadcode : bool;
  num_timeout : bool;
  num_candidates : bool;
  num_fail : bool;
}

let new_ctx ?(under_contract = false) ~nodeadcode env = {
  env;
  nodeadcode;
  under_contract;
  flags = {
    deadcode = false;
    num_timeout = false;
    num_candidates = false;
    num_fail = false;
  };
  retry = None;
}

let clear_abd_flags ctx =
  ctx.flags.num_timeout <- false;
  ctx.flags.num_candidates <- false;
  ctx.flags.num_fail <- false

let save_flags ctx = {
  deadcode = ctx.flags.deadcode;
  num_timeout = ctx.flags.num_timeout;
  num_candidates = ctx.flags.num_candidates;
  num_fail = ctx.flags.num_fail;
}

let restore_flags ctx s =
  ctx.flags.deadcode <- s.deadcode;
  ctx.flags.num_timeout <- s.num_timeout;
  ctx.flags.num_candidates <- s.num_candidates;
  ctx.flags.num_fail <- s.num_fail

let restore_abd_flags ctx s =
  ctx.flags.num_timeout <- s.num_timeout;
  ctx.flags.num_candidates <- s.num_candidates;
  ctx.flags.num_fail <- s.num_fail

let hit_abd_budget ctx =
  ctx.flags.num_timeout || ctx.flags.num_candidates || ctx.flags.num_fail

let solver_flags_of_ctx ctx : Defs.solver_flags = {
  Defs.empty_solver_flags with
  deadcode = ctx.flags.deadcode;
  num_timeout = ctx.flags.num_timeout;
  num_candidates = ctx.flags.num_candidates;
  num_fail = ctx.flags.num_fail;
}

let retry_pool_usage ctx =
  match ctx.retry with
  | None -> None
  | Some pool -> Some (pool.limit - pool.remaining, pool.limit)

let spend_retry_fuel ctx =
  match ctx.retry with
  | None -> ()
  | Some pool ->
    if pool.remaining <= 0 then raise Retry_exhausted;
    pool.remaining <- pool.remaining - 1

let with_retry_pool ctx ~kind ?check ?limit f =
  match ctx.retry with
  | Some _ -> Some (f ())
  | None ->
    let limit = match limit with
      | Some n -> max 0 n
      | None ->
        max 0 (min ctx.env.knobs.abd_timeout_count ctx.env.knobs.abd_candidates_count) in
    let pool = { limit; remaining = limit } in
    ctx.retry <- Some pool;
    let exhausted = ref false in
    Fun.protect
      ~finally:(fun () ->
          ctx.retry <- None;
          ctx.env.on_event
            (Retry { kind; used = limit - pool.remaining; limit; exhausted = !exhausted }))
      (fun () ->
          try Some (f ())
          with Retry_exhausted ->
            exhausted := true;
            Option.iter (fun check ->
                ctx.env.on_event (Limit { check; used = limit; limit })) check;
            None)

let with_retry_budget ctx ?check ?limit f =
  let kind = Option.value ~default:"retry" check in
  with_retry_pool ctx ~kind ?check ?limit f
