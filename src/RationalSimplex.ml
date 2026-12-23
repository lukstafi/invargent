(** Bounded exact rational simplex prototype for LP pending-row reduction
    (#953, #29).

    Test-only module kept out of production libraries. Implements textbook
    Phase-I / Phase-II dictionary simplex over OCaml {!Num.num} with pure
    Bland's rule so degenerate polyhedral cones terminate without cycling.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

open Defs
open Num
open NumLogic

exception Budget_exhausted

type stats = {
  mutable calls : int;
  mutable lp_queries : int;
  mutable phase1_runs : int;
  mutable phase1_pivots : int;
  mutable infeasible_runs : int;
  mutable phase2_pivots : int;
  mutable pivot_row_ops : int;
  mutable dense_pivot_work : int;
  mutable scale_dropped : int;
  mutable witness_hits : int;
  mutable lp_dropped_new : int;
  mutable lp_dropped_old : int;
  mutable budget_exhausted : int;
  mutable max_active_vars : int;
  mutable max_active_rows : int;
  mutable max_num_bits : int;
  mutable max_den_bits : int;
}

let make_stats () = {
  calls = 0;
  lp_queries = 0;
  phase1_runs = 0;
  phase1_pivots = 0;
  infeasible_runs = 0;
  phase2_pivots = 0;
  pivot_row_ops = 0;
  dense_pivot_work = 0;
  scale_dropped = 0;
  witness_hits = 0;
  lp_dropped_new = 0;
  lp_dropped_old = 0;
  budget_exhausted = 0;
  max_active_vars = 0;
  max_active_rows = 0;
  max_num_bits = 0;
  max_den_bits = 0;
}

(* Dictionary invariant:
   - Original unrestricted variables x_0 .. x_{d-1} are encoded as
     x_j = y_j - y_d with y_0 .. y_d >= 0 (variable IDs 0 .. d, so n = d + 1).
   - Constraint slacks s_0 .. s_{m-1} >= 0 carry variable IDs n .. n + m - 1.
   - Row i expresses B[i] = rhs.(i) - sum_{k=0}^{n-1} mat.(i).(k) * N[k]
     with rhs.(i) >= 0 at every primal-feasible basis. *)
type dict = {
  vars : var_name array;
  var_idx : int VarMap.t;
  d : int;
  n : int;
  m : int;
  basis : int array;
  nonbasis : int array;
  mat : num array array;
  rhs : num array;
}

let zero = !/0
let one = !/1
let neg_one = !/(-1)

let eval_w point (vs, c, _) =
  List.fold_left (fun r (v, k) ->
      try r +/ k */ VarMap.find v point with Not_found -> r) c vs

let record_bits stats x =
  if x <>/ zero then (
    let r = Ratio.normalize_ratio (ratio_of_num x) in
    let nb =
      Big_int.num_bits_big_int (Big_int.abs_big_int (Ratio.numerator_ratio r)) in
    let db =
      Big_int.num_bits_big_int (Big_int.abs_big_int (Ratio.denominator_ratio r)) in
    if nb > stats.max_num_bits then stats.max_num_bits <- nb;
    if db > stats.max_den_bits then stats.max_den_bits <- db)

let charge_budget budget n =
  match budget with
  | None -> ()
  | Some b ->
    if !b < n then (
      b := 0;
      raise Budget_exhausted)
    else b := !b - n

(* Perform one basis exchange (leaving row [p], entering column [e]).
   Charges [max 1 m] (dense tableau row count, matching Seidel's row-count
   accounting) before mutating the tableau so an exhausted budget never
   leaves a half-updated dictionary. *)
let pivot_step ~budget ~stats ~phase (mat : num array array) (rhs : num array)
    (basis : int array) (nonbasis : int array)
    (obj_z : num ref) (obj_r : num array) m n p e =
  let dense = max 1 m in
  charge_budget budget dense;
  let touched = ref 1 in
  for i = 0 to m - 1 do
    if i <> p && mat.(i).(e) <>/ zero then incr touched
  done;
  let touched = !touched in
  let row_p = mat.(p) in
  let inv_a = one // row_p.(e) in
  rhs.(p) <- rhs.(p) */ inv_a;
  Option.iter (fun s -> record_bits s rhs.(p)) stats;
  for k = 0 to n - 1 do
    if k = e then row_p.(k) <- inv_a
    else if row_p.(k) <>/ zero then row_p.(k) <- row_p.(k) */ inv_a;
    Option.iter (fun s -> record_bits s row_p.(k)) stats
  done;
  let b_p = rhs.(p) in
  for i = 0 to m - 1 do
    if i <> p then (
      let row_i = mat.(i) in
      let alpha = row_i.(e) in
      if alpha <>/ zero then (
        if b_p <>/ zero then (
          rhs.(i) <- rhs.(i) -/ alpha */ b_p;
          Option.iter (fun s -> record_bits s rhs.(i)) stats);
        row_i.(e) <- minus_num (alpha */ inv_a);
        Option.iter (fun s -> record_bits s row_i.(e)) stats;
        for k = 0 to n - 1 do
          if k <> e then (
            let pk = row_p.(k) in
            if pk <>/ zero then (
              row_i.(k) <- row_i.(k) -/ alpha */ pk;
              Option.iter (fun s -> record_bits s row_i.(k)) stats))
        done))
  done;
  let re = obj_r.(e) in
  if re <>/ zero then (
    if b_p <>/ zero then (
      obj_z := !obj_z +/ re */ b_p;
      Option.iter (fun s -> record_bits s !obj_z) stats);
    obj_r.(e) <- minus_num (re */ inv_a);
    Option.iter (fun s -> record_bits s obj_r.(e)) stats;
    for k = 0 to n - 1 do
      if k <> e then (
        let pk = row_p.(k) in
        if pk <>/ zero then (
          obj_r.(k) <- obj_r.(k) -/ re */ pk;
          Option.iter (fun s -> record_bits s obj_r.(k)) stats))
    done);
  let leaving_id = basis.(p) in
  basis.(p) <- nonbasis.(e);
  nonbasis.(e) <- leaving_id;
  Option.iter (fun s ->
      if phase = 1 then s.phase1_pivots <- s.phase1_pivots + 1
      else s.phase2_pivots <- s.phase2_pivots + 1;
      s.pivot_row_ops <- s.pivot_row_ops + touched;
      s.dense_pivot_work <- s.dense_pivot_work + dense)
    stats

(* Bland's entering rule: among columns with strictly positive reduced cost,
   pick the one carrying the smallest variable ID. *)
let pick_entering_bland nonbasis obj_r n =
  let best = ref (-1) in
  for j = 0 to n - 1 do
    if obj_r.(j) >/ zero then
      if !best = -1 || nonbasis.(j) < nonbasis.(!best) then best := j
  done;
  !best

(* Bland's leaving rule: among rows with mat.(i).(e) > 0, minimize
   rhs.(i) / mat.(i).(e) and break ties by smallest basic variable ID. *)
let pick_leaving_bland basis mat rhs m e =
  let best = ref (-1) in
  let best_ratio = ref zero in
  for i = 0 to m - 1 do
    let a = mat.(i).(e) in
    if a >/ zero then (
      let ratio = rhs.(i) // a in
      if !best = -1 then (
        best := i;
        best_ratio := ratio)
      else
        let c = compare_num ratio !best_ratio in
        if c < 0 || (c = 0 && basis.(i) < basis.(!best)) then (
          best := i;
          best_ratio := ratio))
  done;
  !best

let extract_point ?(extra_nonbasic = (-1, zero)) dict =
  let n_y = dict.d + 1 in
  let y = Array.make n_y zero in
  let e_col, t_val = extra_nonbasic in
  if e_col >= 0 then (
    let id = dict.nonbasis.(e_col) in
    if id < n_y then y.(id) <- t_val);
  for i = 0 to dict.m - 1 do
    let id = dict.basis.(i) in
    if id < n_y then (
      let v =
        if e_col >= 0 then dict.rhs.(i) -/ dict.mat.(i).(e_col) */ t_val
        else dict.rhs.(i) in
      y.(id) <- v)
  done;
  let x_neg = y.(dict.d) in
  let pt = ref VarMap.empty in
  for j = 0 to dict.d - 1 do
    let xj = y.(j) -/ x_neg in
    if xj <>/ zero then pt := VarMap.add dict.vars.(j) xj !pt
  done;
  !pt

let point_of_dict dict = extract_point dict

let feasible_dict ?budget ?stats (rows : NumLinear.Linear.w list) : dict option =
  Option.iter (fun s -> s.phase1_runs <- s.phase1_runs + 1) stats;
  let infeasible () =
    Option.iter (fun s -> s.infeasible_runs <- s.infeasible_runs + 1) stats;
    None in
  let vars_set = ref VarSet.empty in
  let active = ref [] in
  let unsat = ref false in
  List.iter (fun r ->
      if not !unsat then (
        let (vs, c, _) as r = NumLinear.Linear.norm_w ~cmp_v:state_cmp_v r in
        match vs with
        | [] -> if c >/ zero then unsat := true
        | _ ->
          List.iter (fun (v, _) -> vars_set := VarSet.add v !vars_set) vs;
          active := r :: !active))
    rows;
  if !unsat then infeasible ()
  else
    let active = List.rev !active in
    let vars = Array.of_list (VarSet.elements !vars_set) in
    let d = Array.length vars in
    let m = List.length active in
    Option.iter (fun s ->
        if d > s.max_active_vars then s.max_active_vars <- d;
        if m > s.max_active_rows then s.max_active_rows <- m)
      stats;
    let var_idx = ref VarMap.empty in
    Array.iteri (fun i v -> var_idx := VarMap.add v i !var_idx) vars;
    let var_idx = !var_idx in
    let n = d + 1 in
    let mat = Array.init m (fun _ -> Array.make n zero) in
    let rhs = Array.make m zero in
    let min_rhs = ref zero in
    let min_row = ref (-1) in
    List.iteri (fun i (vs, c, _) ->
        let bi = minus_num c in
        rhs.(i) <- bi;
        Option.iter (fun s -> record_bits s bi) stats;
        if bi </ !min_rhs then (
          min_rhs := bi;
          min_row := i);
        let row_i = mat.(i) in
        let sum_a = ref zero in
        List.iter (fun (v, k) ->
            let j = VarMap.find v var_idx in
            row_i.(j) <- row_i.(j) +/ k;
            sum_a := !sum_a +/ k;
            Option.iter (fun s -> record_bits s row_i.(j)) stats)
          vs;
        row_i.(d) <- minus_num !sum_a;
        Option.iter (fun s -> record_bits s row_i.(d)) stats)
      active;
    let basis = Array.init m (fun i -> n + i) in
    let nonbasis = Array.init n (fun j -> j) in
    if !min_row = -1 then
      Some { vars; var_idx; d; n; m; basis; nonbasis; mat; rhs }
    else (
      (* Phase I adds one auxiliary variable z0 >= 0 with coefficient -1 in
         mat (i.e. +z0 on each row's RHS) and maximizes -z0. Pivoting z0 into
         the most negative row restores rhs >= 0 across every row at once. *)
      let n1 = n + 1 in
      let z0_id = n + m in
      let mat1 = Array.init m (fun i ->
          Array.init n1 (fun j -> if j < n then mat.(i).(j) else neg_one)) in
      let nonbasis1 = Array.init n1 (fun j -> if j < n then j else z0_id) in
      let obj_z = ref zero in
      let obj_r = Array.make n1 zero in
      obj_r.(n) <- neg_one;
      pivot_step ~budget ~stats ~phase:1 mat1 rhs basis nonbasis1
        obj_z obj_r m n1 !min_row n;
      let rec loop () =
        if !obj_z >=/ zero then ()
        else
          let e = pick_entering_bland nonbasis1 obj_r n1 in
          if e = -1 then ()
          else
            let p = pick_leaving_bland basis mat1 rhs m e in
            if p = -1 then
              failwith "RationalSimplex.feasible_dict: Phase I objective is bounded above by zero"
            else (
              pivot_step ~budget ~stats ~phase:1 mat1 rhs basis nonbasis1
                obj_z obj_r m n1 p e;
              loop ()) in
      loop ();
      if !obj_z </ zero then infeasible ()
      else (
        (* If z0 remains basic at value 0, pivot it out on any nonzero column
           so the Phase II dictionary carries only original variables and slacks. *)
        let z0_row = ref (-1) in
        for i = 0 to m - 1 do
          if basis.(i) = z0_id then z0_row := i
        done;
        if !z0_row >= 0 then (
          let p = !z0_row in
          let enter_col = ref (-1) in
          for j = 0 to n1 - 1 do
            if mat1.(p).(j) <>/ zero then
              if !enter_col = -1 || nonbasis1.(j) < nonbasis1.(!enter_col) then
                enter_col := j
          done;
          if !enter_col < 0 then
            failwith "RationalSimplex.feasible_dict: degenerate z0 row has no pivot";
          pivot_step ~budget ~stats ~phase:1 mat1 rhs basis nonbasis1
            obj_z obj_r m n1 p !enter_col);
        let z0_col = ref (-1) in
        for j = 0 to n1 - 1 do
          if nonbasis1.(j) = z0_id then z0_col := j
        done;
        if !z0_col < 0 then
          failwith "RationalSimplex.feasible_dict: z0 column missing after Phase I";
        let zc = !z0_col in
        let nonbasis' = Array.init n (fun j ->
            if j < zc then nonbasis1.(j) else nonbasis1.(j + 1)) in
        let mat' = Array.init m (fun i ->
            Array.init n (fun j ->
                if j < zc then mat1.(i).(j) else mat1.(i).(j + 1))) in
        Some { vars; var_idx; d; n; m; basis; nonbasis = nonbasis'; mat = mat'; rhs }))

let feasible ?budget ?stats rows =
  Option.map point_of_dict (feasible_dict ?budget ?stats rows)

let entails_counterexample_dict ?budget ?stats (dict : dict)
    (row : NumLinear.Linear.w) =
  let vs, c, _ = NumLinear.Linear.norm_w ~cmp_v:state_cmp_v row in
  match List.find_opt (fun (v, k) -> k <>/ zero && not (VarMap.mem v dict.var_idx)) vs with
  | Some (v, k) ->
    (* A variable absent from the nonempty polyhedron is unconstrained, so
       one coordinate shift violates the row without pivoting. *)
    let pt = point_of_dict dict in
    let cur = eval_w pt (vs, c, dummy_loc) in
    Some (VarMap.add v ((one -/ cur) // k) pt)
  | None ->
    let n = dict.n and m = dict.m in
    let coeff_y = Array.make n zero in
    let sum_a = ref zero in
    List.iter (fun (v, k) ->
        let j = VarMap.find v dict.var_idx in
        coeff_y.(j) <- coeff_y.(j) +/ k;
        sum_a := !sum_a +/ k)
      vs;
    coeff_y.(dict.d) <- minus_num !sum_a;
    let obj_z = ref c in
    let obj_r = Array.make n zero in
    for j = 0 to n - 1 do
      let id = dict.nonbasis.(j) in
      if id < n then obj_r.(j) <- coeff_y.(id)
    done;
    for i = 0 to m - 1 do
      let id = dict.basis.(i) in
      if id < n then (
        let ci = coeff_y.(id) in
        if ci <>/ zero then (
          if dict.rhs.(i) <>/ zero then obj_z := !obj_z +/ ci */ dict.rhs.(i);
          let row_i = dict.mat.(i) in
          for k = 0 to n - 1 do
            if row_i.(k) <>/ zero then
              obj_r.(k) <- obj_r.(k) -/ ci */ row_i.(k)
          done))
    done;
    Option.iter (fun s ->
        record_bits s !obj_z;
        for k = 0 to n - 1 do record_bits s obj_r.(k) done)
      stats;
    let rec loop () =
      if !obj_z >/ zero then Some (point_of_dict dict)
      else
        let e = pick_entering_bland dict.nonbasis obj_r n in
        if e = -1 then None
        else
          let p = pick_leaving_bland dict.basis dict.mat dict.rhs m e in
          if p = -1 then (
            (* Improving unbounded ray: step to objective value 1. *)
            let t = (one -/ !obj_z) // obj_r.(e) in
            Some (extract_point ~extra_nonbasic:(e, t) dict))
          else (
            pivot_step ~budget ~stats ~phase:2 dict.mat dict.rhs dict.basis
              dict.nonbasis obj_z obj_r m n p e;
            loop ()) in
    loop ()

let entails ?budget ?stats premises row =
  match feasible_dict ?budget ?stats premises with
  | None -> true
  | Some dict -> entails_counterexample_dict ?budget ?stats dict row = None

let row_dominated (vs1, c1, _) (vs2, c2, _) =
  c1 <=/ c2 && List.length vs1 = List.length vs2 &&
  List.for_all2 (fun (v1, k1) (v2, k2) -> v1 = v2 && k1 =/ k2) vs1 vs2

type tagged_lin = {
  idx : int;
  is_new : bool;
  can_be_premise : bool;
  lin : NumLinear.Linear.w;
  norm_vs : (var_name * num) list;
  norm_c : num;
}

let make_pending_reducer ~mode ~pivot_budget ?(min_batch = 0)
    ?(allow_premise_row = fun _ -> true) ?stats () : NumLogic.proj_reducer =
  let budget = ref pivot_budget in
  let stats = match stats with Some s -> s | None -> make_stats () in
  (* The rows of the solver call imply every premise, so infeasible premises
     already decide the call. The solver finds the contradiction itself, from
     the premises alone. *)
  let infeasible = ref false in
  let lp_stopped () = !infeasible || !budget <= 0 in
  let lead_mon (mons, _, _) =
    match mons with (m, _) :: _ -> Some m | [] -> None in
  let linearize_row (mons, c, lc) =
    try
      let vs = List.map (function V [v], k -> v, k | _ -> raise Not_found) mons in
      let lin = NumLinear.Linear.norm_w ~cmp_v:state_cmp_v (vs, c, lc) in
      match lin with
      | [], _, _ -> None
      | _ -> Some lin
    with Not_found -> None in
  let is_eligible_premise w = can_expand_w w && allow_premise_row w in
  let to_tagged ~is_new idx w =
    match lead_mon w, linearize_row w with
    | Some m, Some lin ->
      let norm_vs, norm_c, _ = NumLinear.Linear.normalize_cycle_row lin in
      let can_be_premise = is_eligible_premise w in
      Some (m, { idx; is_new; can_be_premise; lin; norm_vs; norm_c })
    | _ -> None in
  let ineqs_lin_by_mon ineqs =
    MonMap.fold (fun m bounds acc ->
        let rows =
          List.filter_map (fun w ->
              if is_eligible_premise w then linearize_row w else None)
            (unsolve_key m bounds) in
        if rows = [] then acc else MonMap.add m rows acc)
      ineqs MonMap.empty in
  fun ~cmp_m ineqs more_ineqn ineqn ->
    if more_ineqn = [] ||
       (mode <> NumLinear.Scale_only && lp_stopped ()) ||
       List.length more_ineqn + List.length ineqn < min_batch
    then more_ineqn, ineqn
    else (
      stats.calls <- stats.calls + 1;
      let n_new = List.length more_ineqn in
      let n_old = List.length ineqn in
      let keep_new = Array.make n_new true in
      let keep_old = Array.make n_old true in
      let new_by_m = ref MonMap.empty in
      let old_by_m = ref MonMap.empty in
      let add_group tbl m item =
        let prev = try MonMap.find m !tbl with Not_found -> [] in
        tbl := MonMap.add m (item :: prev) !tbl in
      List.iteri (fun i w ->
          match to_tagged ~is_new:true i w with
          | None -> ()
          | Some (m, item) -> add_group new_by_m m item) more_ineqn;
      List.iteri (fun i w ->
          match to_tagged ~is_new:false i w with
          | None -> ()
          | Some (m, item) -> add_group old_by_m m item) ineqn;
      let ineqs_by_m =
        if mode = NumLinear.Lp_with_ineqs then ineqs_lin_by_mon ineqs
        else MonMap.empty in
      let all_keys =
        let add_keys tbl acc =
          MonMap.fold (fun m _ acc -> MonMap.add m () acc) tbl acc in
        let merged =
          add_keys !new_by_m (add_keys !old_by_m (add_keys ineqs_by_m MonMap.empty)) in
        MonMap.fold (fun m _ acc -> m :: acc) merged [] in
      let levels_desc = List.sort (fun a b -> cmp_m b a) all_keys in
      let ctx_lin = ref [] in
      let ctx_changed = ref false in
      let drop_item item =
        if item.is_new then keep_new.(item.idx) <- false
        else keep_old.(item.idx) <- false in
      let drop_entailed item =
        drop_item item;
        if item.is_new then stats.lp_dropped_new <- stats.lp_dropped_new + 1
        else stats.lp_dropped_old <- stats.lp_dropped_old + 1 in
      let tier0_dedup fixed_rows old_items new_items =
        let open NumLinear.Linear in
        let fixed_idx =
          List.fold_left (fun idx row ->
              let nvs, nc, _ = normalize_cycle_row row in
              match CombMap.find_opt nvs idx with
              | Some c when c >=/ nc -> idx
              | _ -> CombMap.add nvs nc idx)
            CombMap.empty fixed_rows in
        let old_best = ref CombMap.empty in
        List.iter (fun item ->
            match CombMap.find_opt item.norm_vs fixed_idx with
            | Some fc when fc >=/ item.norm_c ->
              drop_item item;
              stats.scale_dropped <- stats.scale_dropped + 1
            | _ ->
              match CombMap.find_opt item.norm_vs !old_best with
              | Some prev when prev.norm_c >=/ item.norm_c ->
                drop_item item;
                stats.scale_dropped <- stats.scale_dropped + 1
              | Some prev ->
                if item.can_be_premise then (
                  drop_item prev;
                  stats.scale_dropped <- stats.scale_dropped + 1;
                  old_best := CombMap.add item.norm_vs item !old_best)
              | None ->
                if item.can_be_premise then
                  old_best := CombMap.add item.norm_vs item !old_best)
          old_items;
        let new_best = ref CombMap.empty in
        List.iter (fun item ->
            match CombMap.find_opt item.norm_vs fixed_idx with
            | Some fc when fc >=/ item.norm_c ->
              drop_item item;
              stats.scale_dropped <- stats.scale_dropped + 1
            | _ ->
              match CombMap.find_opt item.norm_vs !old_best with
              | Some prev when prev.norm_c >=/ item.norm_c ->
                drop_item item;
                stats.scale_dropped <- stats.scale_dropped + 1
              | Some prev ->
                if item.can_be_premise then (
                  drop_item prev;
                  stats.scale_dropped <- stats.scale_dropped + 1;
                  old_best := CombMap.remove item.norm_vs !old_best;
                  new_best := CombMap.add item.norm_vs item !new_best)
              | None ->
                match CombMap.find_opt item.norm_vs !new_best with
                | Some prev when prev.norm_c >=/ item.norm_c ->
                  drop_item item;
                  stats.scale_dropped <- stats.scale_dropped + 1
                | Some prev ->
                  if item.can_be_premise then (
                    drop_item prev;
                    stats.scale_dropped <- stats.scale_dropped + 1;
                    new_best := CombMap.add item.norm_vs item !new_best)
                | None ->
                  if item.can_be_premise then
                    new_best := CombMap.add item.norm_vs item !new_best)
          new_items;
        let old_surv =
          List.filter (fun item -> keep_old.(item.idx)) old_items in
        let new_surv =
          List.filter (fun item -> keep_new.(item.idx)) new_items in
        old_surv, new_surv in
      let lp_filter_batch premises items =
        if items = [] || premises = [] || lp_stopped () then items
        else
          try
            match feasible_dict ~budget ~stats premises with
            | None ->
              infeasible := true;
              List.iter drop_entailed items;
              []
            | Some dict ->
              let norm_premises =
                List.map NumLinear.Linear.normalize_cycle_row premises in
              let base_pt = point_of_dict dict in
              let witnesses = ref [base_pt] in
              let witness_count = ref 1 in
              let rec loop acc = function
                | [] -> List.rev acc
                | item :: rest ->
                  if List.exists (fun pt -> eval_w pt item.lin >/ zero) !witnesses then (
                    stats.witness_hits <- stats.witness_hits + 1;
                    loop (item :: acc) rest)
                  else if List.exists
                      (row_dominated (item.norm_vs, item.norm_c, dummy_loc))
                      norm_premises then (
                    drop_item item;
                    stats.lp_dropped_new <- stats.lp_dropped_new + 1;
                    loop acc rest)
                  else (
                    stats.lp_queries <- stats.lp_queries + 1;
                    match entails_counterexample_dict ~budget ~stats dict item.lin with
                    | None ->
                      drop_item item;
                      stats.lp_dropped_new <- stats.lp_dropped_new + 1;
                      loop acc rest
                    | Some pt ->
                      if !witness_count < 32 then (
                        witnesses := pt :: !witnesses;
                        incr witness_count);
                      loop (item :: acc) rest) in
              loop [] items
          with Budget_exhausted ->
            stats.budget_exhausted <- stats.budget_exhausted + 1;
            List.filter (fun item ->
                if item.is_new then keep_new.(item.idx) else keep_old.(item.idx))
              items in
      let premise_lins items =
        List.filter_map (fun x -> if x.can_be_premise then Some x.lin else None) items in
      let lp_prune_subset fixed_rows items =
        if items = [] || lp_stopped () then items
        else
          let rec take kept = function
            | [] -> List.rev kept
            | item :: rest ->
              let others =
                fixed_rows @
                premise_lins (List.rev kept) @
                premise_lins rest in
              if others = [] then take (item :: kept) rest
              else
                let norm_others =
                  List.map NumLinear.Linear.normalize_cycle_row others in
                if List.exists
                    (row_dominated (item.norm_vs, item.norm_c, dummy_loc))
                    norm_others then (
                  drop_item item;
                  if item.is_new then
                    stats.lp_dropped_new <- stats.lp_dropped_new + 1
                  else
                    stats.lp_dropped_old <- stats.lp_dropped_old + 1;
                  take kept rest)
                else
                  try
                    stats.lp_queries <- stats.lp_queries + 1;
                    match feasible_dict ~budget ~stats others with
                    | None ->
                      infeasible := true;
                      drop_entailed item;
                      List.rev_append kept rest
                    | Some dict ->
                      match entails_counterexample_dict ~budget ~stats dict item.lin with
                      | None ->
                        drop_item item;
                        if item.is_new then
                          stats.lp_dropped_new <- stats.lp_dropped_new + 1
                        else
                          stats.lp_dropped_old <- stats.lp_dropped_old + 1;
                        take kept rest
                      | Some _ -> take (item :: kept) rest
                  with Budget_exhausted ->
                    stats.budget_exhausted <- stats.budget_exhausted + 1;
                    List.rev_append kept (item :: rest) in
          take [] items in
      List.iter (fun m ->
          let ineqs_L = try MonMap.find m ineqs_by_m with Not_found -> [] in
          let old_L =
            List.rev (try MonMap.find m !old_by_m with Not_found -> []) in
          let new_L =
            List.rev (try MonMap.find m !new_by_m with Not_found -> []) in
          (* Infeasible premises entail every row. A level eliminated before
             theirs adds nothing to the contradiction. *)
          if !infeasible then List.iter drop_entailed (old_L @ new_L) else
          let fixed_L = ineqs_L @ !ctx_lin in
          let old_surv, new_surv = tier0_dedup ineqs_L old_L new_L in
          let old_surv, new_surv =
            if mode = NumLinear.Scale_only || (new_surv = [] && not !ctx_changed) then
              old_surv, new_surv
            else
              let old_prem = premise_lins old_surv in
              let premises = fixed_L @ old_prem in
              let new_surv = lp_filter_batch premises new_surv in
              let new_prem_surv = premise_lins new_surv in
              if new_prem_surv = [] && not !ctx_changed then old_surv, new_surv
              else
                let new_surv' =
                  match new_surv with
                  | [] | [_] -> new_surv
                  | _ -> lp_prune_subset (fixed_L @ old_prem) new_surv in
                let new_prem' = premise_lins new_surv' in
                let old_surv' = lp_prune_subset (fixed_L @ new_prem') old_surv in
                old_surv', new_surv' in
          let new_prem = premise_lins new_surv in
          if new_prem <> [] then ctx_changed := true;
          let added = ineqs_L @ new_prem @ premise_lins old_surv in
          ctx_lin := List.rev_append added !ctx_lin)
        levels_desc;
      let filter_arr keep rows =
        let rec loop i acc = function
          | [] -> List.rev acc
          | x :: xs -> loop (i + 1) (if keep.(i) then x :: acc else acc) xs in
        loop 0 [] rows in
      filter_arr keep_new more_ineqn, filter_arr keep_old ineqn)
