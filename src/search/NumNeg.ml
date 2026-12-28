(** Negative-branch guard synthesis and separating hyperplanes for the native
    numeric sort ({!NumSort}, #349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Aux
open Defs
open Num
open NumDefs
open NumLogic

let separating_guard_max_rows = 1000
let separating_guard_max_variables = 3

exception Out_of_fuel

let guard_separator_exhausted (env : NumEnv.t) =
  match env.guard with
  | None -> false
  | Some budget -> budget.separator_skip ()

let separating_guard_charge (env : NumEnv.t) () =
  let on_limit _ =
    Option.iter (fun (budget : NumEnv.guard_hooks) -> budget.separator_limit ())
      env.guard in
  let rows = NumEnv.counted_row_charge ~on_limit env separating_guard_max_rows in
  let rows = match env.guard with
    | None -> rows
    | Some budget ->
      fun n ->
        if budget.separator_skip () then raise (Projection_limit Rows);
        rows n in
  NumEnv.charge_guard_rows env ~kind:Guard_separator rows

(* Valid affine inequalities on a cell form a polyhedral cone in the
   coefficients of the inequality. Farkas multipliers give its existential
   description. Project them away before comparing the forbidden and live
   cells, so a live cell may keep any one of its points. *)
let solve_forbidden ~charge forbidden =
  let rec loop states = function
    | [] -> Some (List.rev states)
    | (cnj, _) :: rest ->
      match satisfiable_charged ~charge:(charge ()) cnj with
      | Left _ -> loop states rest
      | Right state -> loop (state :: states) rest in
  try loop [] forbidden with Projection_limit _ | Nonlinear_elimination -> None

let separating_guard_of_states (env : NumEnv.t) ~variables ~live ~forbidden_states
    ~fuel ~accept loc =
  if forbidden_states = [] || guard_separator_exhausted env then None else
  (* Every solve here is capped. Running out of rows ends the search with
     no guard found. *)
  let charge = separating_guard_charge env in
  let satisfiable ?state cnj = satisfiable_charged ~charge:(charge ()) ?state cnj
  and satisfiable_exn ?state cnj =
    satisfiable_case_charged ~charge:(charge ()) ?state (fun _ _ -> true) cnj
  and implies_cnj state cnj = implies_cnj_charged ~charge:(charge ()) state cnj in
  try
    let fresh = Terms.fresh_num_var in
    let normal = VarSet.fold (fun v cols -> VarMap.add v (fresh ()) cols)
        variables VarMap.empty in
    let offset = fresh () in
    let spend () = if !fuel <= 0 then raise Out_of_fuel else decr fuel in
    let validity columns constant eqs bounds =
      spend ();
      affine_validity ~fresh ~charge:(charge ()) loc columns constant eqs bounds in
    let columns = VarMap.map (fun a -> [a, !/1], !/0) normal in
    let case_cones state =
      let cases = ref [] in
      let collect eqs bounds =
        cases := validity columns [offset, !/1] eqs bounds :: !cases; false in
      (* Returning false asks the visitor to continue through every feasible arm. *)
      ignore (state_has_case ~charge:(charge ()) collect state);
      !cases in
    let forbidden_cones = concat_map case_cones forbidden_states in
    (* Without a satisfiable forbidden cell there is nothing to separate from;
       solving over [live_cones] alone would synthesize an arbitrary bound. *)
    if forbidden_cones = [] then None else
    let live_cones = List.map (fun state -> List.concat (case_cones state)) live in
    let names = List.sort compare (offset :: List.map snd (varmap_to_assoc normal)) in
    let model (eqs, bounds, _, _) =
      let assign values v =
        VarMap.add v (nearest_in_interval (coordinate_interval eqs bounds values v) (!/0)) values in
      let values = List.fold_left assign VarMap.empty names in
      let vs = List.map (fun (v, a) -> Coord.of_var v, VarMap.find a values) (varmap_to_assoc normal) in
      expand_w (norm_w ~cmp_v:compare (vs, VarMap.find offset values, loc)) in
    (* All projected rows are homogeneous. A common rescaling turns finitely
       many strict violations into weak inequalities with unit margins. *)
    let violation lc x y = Leq (Add [y; Cst (1, 1)], x, lc) in
    let rec select state = function
      | [] -> Some (model state)
      | cone :: rest -> find_map (fun atom ->
          find_map (fun side ->
              spend ();
              match satisfiable ~state side with
              | Left _ -> None | Right next -> select next rest)
            (atom_violations violation atom)) cone in
    let full = !fuel in
    let attempt f = fuel := full;
      try f () with Out_of_fuel | Projection_limit _ | Nonlinear_elimination -> None in
    let single cone = select (satisfiable_exn cone) live_cones in
    match attempt (fun () -> match single (List.concat forbidden_cones) with
        | None -> None | Some w -> accept [w]) with
    | Some _ as answer -> answer
    | None when List.length forbidden_cones <= 1 || guard_separator_exhausted env -> None
    | None ->
      let cones = List.map satisfiable_exn forbidden_cones in
      (* In different cells independently selected normals may preserve
         different tuples. Fix witnesses first, then solve one linear
         coefficient system per forbidden cell at the very same points. *)
      let samples state =
        let facts = formula_of_state state in
        let hidden = VarSet.diff (fvs_formula facts) variables in
        let cases = ref [] in
        let collect eqs bounds = spend (); cases := (eqs, bounds) :: !cases; false in
        List.iter (fun cell -> match satisfiable cell with
            | Left _ -> ()
            | Right st ->
              ignore (state_has_case ~charge:(charge ()) collect st))
          (project_exists_charged ~charge:(charge ()) ~vars:hidden facts);
        !cases in
      (* With the other witnesses fixed, coefficients in each surviving system
         K already protect them. A new point x is blocked exactly when every
         (a,c) in K satisfies a.x+c <= 0. Dualize K with coefficient (x,1).
         The last live cell must miss all of these blocking polyhedra at once. *)
      let evaluation = VarMap.fold (fun v a cols -> VarMap.add a ([v, !/1], !/0) cols)
          normal (VarMap.singleton offset ([], !/1)) in
      let last_point states cells yield =
        let blocked = List.map (fun (eqs, bounds, _, _) -> validity evaluation [] eqs bounds) states in
        let slack = fresh () in
        let e = Lin (1, 1, slack) in
        let positive lc x y = Leq (Add [y; e], x, lc) in
        let last a b = match a = slack, b = slack with
          | true, false -> 1 | false, true -> -1 | _ -> state_cmp_v a b in
        let rec outside state = function
          | [] ->
            let eqs, bounds, _, _ = solve ~charge:(charge ())
                ~cnj:(formula_of_state state)
                ~cmp_v:last ~cmp_w:(order_rows last) (fun _ -> false) in
            let choose values v x = nearest_in_interval (coordinate_interval eqs bounds values v) x in
            let gap = choose VarMap.empty slack (!/1) in
            if gap <=/ !/0 then None else
            let point = VarSet.fold (fun v values -> VarMap.add v (choose values v (!/0)) values)
                variables (VarMap.singleton slack gap) in
            yield point
          | region :: rest -> find_map (fun atom -> find_map (fun side ->
                spend ();
                match satisfiable ~state side with
                | Right next when not (implies_cnj next [Leq (e, Cst (0, 1), loc)]) ->
                  outside next rest
                | _ -> None) (atom_violations positive atom)) region in
        find_map (fun (eqs, bounds) -> outside (eqs, bounds, [], []) blocked) cells in
      let refinable = ref false in
      let rec fit grid states = function
        | [] -> accept (List.map model states)
        | cells :: rest ->
          let at_point point =
            let vs = VarMap.fold (fun v a xs -> (Coord.of_var a, VarMap.find v point) :: xs) normal [Coord.of_var offset, !/1] in
            let face = Leq (Cst (1, 1), expand_w (norm_w ~cmp_v:compare (vs, !/0, loc)), loc) in
            try fit grid (List.map (fun st -> satisfiable_exn ~state:st [face]) states) rest
            with Terms.Contradiction _ -> None in
          if rest = [] then last_point states cells at_point else
          let sample (eqs, bounds) =
            let rec assign values = function
              | [] -> at_point values
              | v :: vs ->
                let lo, hi as limits = coordinate_interval eqs bounds values v in
                (match lo, hi with Some l, Some h when l =/ h -> () | _ -> refinable := true);
                let middle = match lo, hi with Some l, Some h -> [(l +/ h) // !/2] | _ -> [] in
                let ends = map_some (fun x -> x) [lo; hi] in
                let values_at_v = unique_sorted ~cmp:compare_num
                    (middle @ ends @ List.map (nearest_in_interval limits) grid) in
                find_map (fun x -> spend (); assign (VarMap.add v x values) vs) values_at_v in
            assign VarMap.empty (VarSet.elements variables) in
          find_map sample cells in
      attempt (fun () ->
          let rec faces chosen = function
            | [] -> Some (List.rev chosen)
            | cone :: rest ->
              Option.bind (single cone) (fun form -> faces (form :: chosen) rest) in
          match faces [] forbidden_cones with None -> None | Some faces ->
          match accept faces with Some _ as guard -> guard | None ->
          let degrees cells = List.fold_left (fun n (eqs, _) ->
              max n (VarSet.fold (fun v count -> if MonMap.mem (Coord.of_var v) eqs then count else count + 1)
                       variables 0)) 0 cells in
          (* Any point retained in a smaller live region also witnesses a
             containing one. Apply this only after private indices are projected. *)
          let subset a b = List.for_all (fun (ae, ab) ->
              List.exists (fun (be, bb) ->
                  spend (); implies_cnj (ae, ab, [], []) (expand_eqineqs be bb)) b) a in
          let required = List.fold_left (fun old st ->
              let cells = samples st in
              if List.exists (fun prior -> subset prior cells) old then old
              else cells :: List.filter (fun prior -> not (subset cells prior)) old) [] live in
          let cases = List.map (fun c -> degrees c, c) required in
          let cases = List.map snd (List.stable_sort (fun (a, _) (b, _) -> compare a b) cases) in
          (* Increasing numerator and denominator bounds eventually include
             every rational witness tuple. Endpoints and midpoints also work
             when a coordinate has no small rational in its interval. *)
          let rec refine height grid =
            refinable := false;
            match fit grid cones cases with
            | Some _ as answer -> answer
            | None when not !refinable -> None
            | None ->
              spend ();
              let n = height + 1 in
              let rec add k grid = if k > n then grid else
                  let a = !/k // !/n and b = !/n // !/k in
                  add (k + 1) (a :: b :: minus_num a :: minus_num b :: grid) in
              refine n (unique_sorted ~cmp:compare_num (add 1 grid)) in
          refine 0 [!/0])
  with Projection_limit _ | Nonlinear_elimination -> None

let separating_guard env ~variables ~live ~forbidden ~fuel ~accept loc =
  if forbidden = [] || guard_separator_exhausted env then None else
  match solve_forbidden ~charge:(separating_guard_charge env) forbidden with
  | None | Some [] -> None
  | Some forbidden_states ->
    separating_guard_of_states env ~variables ~live ~forbidden_states ~fuel ~accept loc

let sparse_separating_guard env ~variables ~live ~forbidden_states ~fuel ~accept loc =
  if forbidden_states = [] || guard_separator_exhausted env then None else
  let search variables =
    separating_guard_of_states env ~variables ~live ~forbidden_states ~fuel ~accept loc in
  if VarSet.cardinal variables <= separating_guard_max_variables
  then search variables else
    let vs = VarSet.elements variables in
    let n_vs = List.length vs in
    let rec search_subsets k chosen rem_len = function
      | _ when k = 0 -> search chosen
      | _ when rem_len < k -> None
      | [] -> None
      | v :: vs ->
        match search_subsets (k - 1) (VarSet.add v chosen) (rem_len - 1) vs with
        | Some _ as guard -> guard
        | None ->
          if rem_len - 1 < k then None
          else if guard_separator_exhausted env then None
          else search_subsets k chosen (rem_len - 1) vs in
    let rec of_size k =
      if k > separating_guard_max_variables then None else
        match search_subsets k VarSet.empty n_vs vs with
        | None ->
          if k + 1 > separating_guard_max_variables then None
          else if guard_separator_exhausted env then None
          else of_size (k + 1)
        | guard -> guard in
    of_size 1

(* What a guard does to a live state. Integer variables need an integer point.
   A product or a limit can leave open whether there is one. *)
type verdict = Kept | Undecided | Lost

let nonparam_uni q ~bvs v = q.uni_v v && not (VarSet.mem v bvs)

let negation_order q ~bvs =
  let base_cmp = make_cmp q in
  let cmp_v v1 v2 =
    let c1 = nonparam_uni q ~bvs v1 and c2 = nonparam_uni q ~bvs v2 in
    if c1 = c2 then base_cmp v1 v2 else if c1 then -1 else 1 in
  cmp_v, order_rows cmp_v

let negation_elim_pre_solved
    ?(satisfiable = fun ?state f -> NumLogic.satisfiable ?state f)
    ?(implies_cnj = fun st f -> NumLogic.implies_cnj st f)
    ?upward_of
    ?(rigid_params = VarSet.empty)
    (env : NumEnv.t) q ~bvs ~verif_cns neg_cns =
  let upward_of = Option.value upward_of ~default:q.upward_of in
  let live = List.map snd verif_cns in
  if neg_cns = [] then [] else
  (* Pre-solve any forbidden branch the caller has not already solved: drop
     branches proved unsatisfiable so syntactic negation, [choose], and
     [sparse_separating_guard] never run on impossible guards, and reuse the
     solved states across [excludes] and every subset in
     [sparse_separating_guard]. Keep entries whose check hits the row cap so
     budget exhaustion falls back conservatively, without charging the shared
     guard-work budget before [sparse_separating_guard] is actually entered. *)
  let neg_cns, forbidden_states, hit_limit =
    let rec loop kept states hit = function
      | [] -> List.rev kept, List.rev states, hit
      | (g, Some state) :: rest ->
        loop ((g, Some state) :: kept) (state :: states) hit rest
      | (g, None) :: rest ->
        let outcome =
          try Some (satisfiable_charged
                      ~charge:(NumEnv.counted_row_charge env separating_guard_max_rows)
                      g.Sort.cell)
          with Projection_limit _ -> None in
        match outcome with
        | Some (Left _) -> loop kept states hit rest
        | Some (Right state) ->
          loop ((g, Some state) :: kept) (state :: states) hit rest
        | None ->
          loop ((g, None) :: kept) states true rest in
    loop [] [] false neg_cns in
  if neg_cns = [] then [] else
  let contradicted state d =
    match satisfiable ~state d with
    | Right _ -> false
    | Left (Terms.Contradiction _) -> true
    | Left exn -> raise exn in
  let validated_num live d =
    List.fold_left
      (fun count state -> if contradicted state d then count + 1 else count)
      0 live in
  let killed prem d =
    try contradicted (Lazy.force prem) d
    with Terms.Contradiction _ -> true in
  let score d =
    let broken, refuted =
      List.fold_left
        (fun (broken, refuted as acc) (prem, full) ->
           if not (contradicted full d) then acc
           else
             broken + 1,
             if killed prem d then refuted else refuted + 1)
        (0, 0) verif_cns in
    broken, refuted, formula_size d in
  let better (b1, r1, s1) (b2, r2, s2) =
    (* A refuted arm still admits the input but contradicts the result. *)
    r1 < r2 || (r1 = r2 && (b1 < b2 || (b1 = b2 && s1 > s2))) in
  let cmp_v, cmp_w = negation_order q ~bvs in
  let uni_v = nonparam_uni q ~bvs in
  let is_rigid_uni v = uni_v v && VarSet.mem v rigid_params in
  let foreign_uni v = uni_v v && not (VarSet.mem v rigid_params) in
  (* An outer rigid parameter may appear in a candidate guard only alongside a
     predicate parameter [w ∈ bvs] or existential witness [not (q.uni_v w)]
     that it lexically encloses; pure outer-rigid constraints stay in
     [guard_cnj] and are never proposed. *)
  let rigid_anchored vs =
    not (VarSet.exists is_rigid_uni vs)
    || VarSet.exists (fun w ->
           (VarSet.mem w bvs || not (q.uni_v w))
           && VarSet.for_all (fun u ->
                  not (is_rigid_uni u)
                  || (q.cmp_v u w = Left_of && upward_of u w)) vs) vs in
  let cand_scope_ok d =
    List.for_all (fun a ->
        let vs = fvs_atom a in
        not (VarSet.exists foreign_uni vs) && rigid_anchored vs)
      d in
  let revert cnj =
    let rev_sb, _, _, _ =
      solve ~cnj ~cmp_v ~cmp_w q.uni_v in
    MonMap.fold (fun m w acc ->
        match m with
        | V [v] when foreign_uni v -> VarMap.add v (expand_w w) acc
        | V [v] when is_rigid_uni v && not (VarSet.exists uni_v (fvs_w w)) ->
          VarMap.add v (expand_w w) acc
        | _ -> acc) rev_sb VarMap.empty in
  (* A variable in [n ≤ n+1] cancels. Negating the resulting constant
     would exclude every arm. Check scope on the remaining variables. *)
  let kept = VarSet.union bvs rigid_params in
  let premise_bound = function
    | Leq _ as a when VarSet.subset (fvs_atom a) kept ->
      (try match flatten ~cmp_v a with
         | Leq_w ((_ :: _, _, _) as w) -> expand_atom_opt false w
         | _ -> None
       with Projection_limit _ -> None)
    | _ -> None in
  let public = List.map
      (fun (Sort.{cell = cnj; premise; loc}, _) ->
         let rev_sb = revert cnj in
         let cnj = List.map (nsubst_atom rev_sb) cnj in
         let is_guard_atom a =
           let vs = fvs_atom a in
           VarSet.exists foreign_uni vs || not (rigid_anchored vs) in
         let guard_cnj, cnj = List.partition is_guard_atom cnj in
         let atoms = NumPrune.prune_redund env ~cmp_v ~cmp_w guard_cnj cnj in
         (* Even among kept inputs, two bounds can be equivalent in the
            forbidden cell and exclude different live arms outside it. *)
         let missing = List.filter (fun a ->
             cand_scope_ok [a] && not (List.exists (eq_atom a) atoms))
             (List.filter_map premise_bound premise) in
         atoms @ missing, loc) neg_cns in
  let try_candidate ?key ((_, sel) as acc) d =
    if not (cand_scope_ok d) then acc
    else
      let key = match key with Some k -> k | None -> score d in
      if better key sel then (d, key) else acc in
  let try_leq loc acc lhs rhs =
    let w = NumDefs.diff lhs rhs in
    let k = denom w in
    match NumDefs.scale_term_big_int (Big_int.minus_big_int k) w with
    | None -> acc
    | Some lhs -> try_candidate acc [Leq (lhs, Cst (-1, 1), loc)] in
  let n_live = List.length live in
  let res = concat_map (fun (cnj, loc) ->
      let d, _ = List.fold_left
          (fun acc c ->
             match c with
             | Leq (lhs, rhs, _) -> try_leq loc acc lhs rhs
             | Eq (lhs, rhs, _) ->
               let w = NumDefs.diff lhs rhs in
               let k = denom w in
               let acc, d1_zero =
                 match NumDefs.scale_term_big_int (Big_int.minus_big_int k) w with
                 | None -> acc, false
                 | Some lhs1 ->
                   let d1 = [Leq (lhs1, Cst (-1, 1), loc)] in
                   let (d1N, _, _) as key = score d1 in
                   try_candidate ~key acc d1, d1N = 0 in
               if d1_zero then acc
               else
                 (match NumDefs.scale_term_big_int k w with
                  | None -> acc
                  | Some lhs2 -> try_candidate acc [Leq (lhs2, Cst (-1, 1), loc)])
             | Opti _ -> acc
             | Subopti (t1, t2, _) ->
               let k1 = denom t1 and k2 = denom t2 in
               (match NumDefs.scale_term_big_int (Big_int.minus_big_int k1) t1,
                      NumDefs.scale_term_big_int (Big_int.minus_big_int k2) t2 with
                | Some lhs1, Some lhs2 ->
                  try_candidate acc
                    [Leq (lhs1, Cst (-1, 1), loc);
                     Leq (lhs2, Cst (-1, 1), loc)]
                | _ -> acc))
          ([], (n_live, n_live, 0)) cnj in
      d) public in
  (* A fixed unit gap can eliminate a live fractional instance, and two
     independently chosen sides can eliminate it only in conjunction.
     Retry with one strict separating alternative per forbidden branch. *)
  let excludes formula = List.for_all (fun (Sort.{cell = bad; _}, state_opt) ->
      let sat = match state_opt with
        | Some state -> satisfiable ~state formula
        | None -> satisfiable (formula @ bad) in
      match sat with Left _ -> true | Right _ -> false) neg_cns in
  (* Each question has a row limit of its own, or the verdict on a state would
     depend on how many states there are. The work of a guard search still has
     one limit, so ask first whether the state is certainly lost: a proven loss
     must not read as undecided once that runs out. *)
  let judge ~charge guard state =
    if contradicted state guard then Lost else
      try
        let kept on_limit = satisfiable_sorted_charged ~charge:(charge ()) ~on_limit
            (formula_of_state state @ guard) in
        if not (kept true) then Lost else if kept false then Kept else Undecided
      with Coefficient_overflow _ -> Undecided in
  (* For a guard that keeps every live state over the rationals. A state
     without an integer point of its own asks for no more than that. *)
  let judge_all ~charge guard =
    List.fold_left (fun verdict state ->
        if verdict = Lost then Lost else
          match judge ~charge guard state with
          | Kept -> verdict
          | Undecided -> Undecided
          | Lost -> if judge ~charge [] state = Lost then verdict else Lost)
      Kept live in
  let rational = validated_num live res = 0 && excludes res in
  let first =
    if not rational then Lost
    else
      judge_all res
        ~charge:(fun () ->
            NumEnv.counted_row_charge env separating_guard_max_rows) in
  if first = Kept then res else
  (* The first undecided guard is the answer only if no guard is proven. *)
  let reserve verdict guard = ref (if verdict = Undecided then Some guard else None) in
  let hold reserved verdict guard =
    if verdict = Undecided && Option.is_none !reserved then reserved := Some guard;
    verdict in
  let charge () = NumEnv.search_row_charge env "negation_elim.witness" in
  let undecided_all = reserve first res in
  (* The first guard that keeps every live state over the rationals only. It
     is a better last resort than one that contradicts a state outright. *)
  let rational_all = ref (if rational then Some res else None) in
  let keeps_all guard =
    if Option.is_none !rational_all then rational_all := Some guard;
    hold undecided_all (judge_all ~charge guard) guard in
  let gap = Terms.fresh_num_var () in
  let epsilon = Lin (1, 1, gap) and zero = Cst (0, 1) in
  let positive loc a b = Leq (Add [b; epsilon], a, loc) in
  let nonpositive = [Leq (epsilon, zero, dummy_loc)] in
  let choices = List.map (fun (cnj, loc) ->
      concat_map (fun a -> atom_violations (fun _ -> positive loc) a) cnj) public in
  let fuel = ref env.knobs.abd_timeout_count in
  (* On integer inputs the difference between the two sides is a multiple
     of 1/d, where d clears their denominators. Once the gap is at most
     1/d for every row, shrinking it cannot admit another integer point. *)
  let smaller_gap_can_help chosen formula denominator =
    VarSet.exists (fun v -> var_sort v <> Int_sort) (fvs_formula formula) ||
    List.exists (function
        | Leq (a, b, _) ->
          Big_int.lt_big_int (Big_int.big_int_of_int denominator)
            (lcm_big_int (denom a) (denom b))
        | _ -> true) chosen in
  let specialize ~accept live chosen =
    let rec step denominator =
      let subst = VarMap.singleton gap (Cst (1, denominator)) in
      let formula = List.map (nsubst_atom subst) chosen in
      let retry () =
        if denominator = max_int then None
        else step (if denominator > max_int / 2 then max_int else 2 * denominator) in
      if not (cand_scope_ok formula) then None
      else if validated_num live formula <> 0 then retry ()
      else if not (excludes formula) then None
      else match accept formula with
        | Kept -> Some formula
        | Undecided -> None
        | Lost ->
          if !fuel <= 0 || not (smaller_gap_can_help chosen formula denominator)
          then None
          else (decr fuel; retry ()) in
    step 1 in
  let exception No_margin in
  let rec choose finish states chosen = function
    | [] -> finish chosen
    | alternatives :: rest ->
      find_map (fun side ->
          if !fuel <= 0 then None else (
            decr fuel;
            try
              let extend state =
                let next = match satisfiable ~state side with
                  | Right st -> st
                  | Left exn -> raise exn in
                if implies_cnj next nonpositive then raise No_margin;
                next in
              choose finish (List.map extend states) (List.rev_append side chosen) rest
            with Terms.Contradiction _ | No_margin -> None)) alternatives in
  let choose_for ~accept states =
    choose (specialize ~accept states) states [] choices in
  (* The picks for the single branches may contradict each other, or together
     lose every live arm. If no separator preserves all arms, spend the
     remaining choice fuel on a guard that preserves one. *)
  let fallback () =
    let res = Option.value ~default:res !rational_all in
    let verdicts = List.map (judge ~charge res) live in
    if !fuel <= 0 || List.mem Kept verdicts then res
    else
      let undecided =
        reserve (if List.mem Undecided verdicts then Undecided else Lost) res in
      (* A guard that refutes an arm cannot be an answer, while one that
         excludes the premises of every arm still can (#605). A contradiction
         excludes them too, but any guard is better than that. *)
      let consistent = is_right (satisfiable res) in
      let refutes guard =
        List.exists (fun (prem, full) ->
            judge ~charge guard full = Lost &&
            (try judge ~charge guard (Lazy.force prem) <> Lost
             with Terms.Contradiction _ -> false)) verif_cns in
      let witness state =
        (* Decided inside [choose], so that a rejected guard makes it try
           another side of the same forbidden cell. *)
        let accept guard =
          match judge ~charge guard state with
          | Lost -> Lost
          | _ when consistent && refutes guard -> Lost
          | verdict -> hold undecided verdict guard in
        choose_for ~accept [state] in
      match find_map witness live with
      | Some guard -> guard
      | None -> Option.value ~default:res !undecided in
  let partial () =
    match !undecided_all with Some guard -> guard | None -> fallback () in
  try match choose_for ~accept:keeps_all live with
    | Some formula -> formula
    | None ->
      if hit_limit then (
        Option.iter (fun (budget : NumEnv.guard_hooks) -> budget.separator_limit ())
          env.guard;
        partial ())
      else
        let variables = vars_of_map (fun (cnj, _) -> fvs_formula cnj) public in
        let loc = List.fold_left (fun lc (g, _) -> loc_union lc g.Sort.loc) dummy_loc neg_cns in
        let accept forms =
          let chosen = List.map (fun w -> Leq (epsilon, w, loc)) forms in
          let has_margin state = match satisfiable ~state chosen with
            | Left _ -> false | Right next -> not (implies_cnj next nonpositive) in
          if List.for_all has_margin live then specialize ~accept:keeps_all live chosen else None in
        let separator =
          try sparse_separating_guard env ~variables ~live ~forbidden_states
                ~fuel:(ref env.knobs.abd_timeout_count) ~accept loc
          with Out_of_fuel -> None in
        match separator with Some guard -> guard | None -> partial ()
  with Coefficient_overflow _ -> Option.value ~default:res
      (match !undecided_all with None -> !rational_all | guard -> guard)

let negation_elim ?satisfiable ?implies_cnj ?upward_of ?rigid_params env q ~bvs ~verif_cns neg_cns =
  let verif_cns = List.map (fun st -> Lazy.from_val st, st) verif_cns in
  negation_elim_pre_solved ?satisfiable ?implies_cnj ?upward_of ?rigid_params env q ~bvs ~verif_cns
    (List.map (fun (cell, loc) -> Sort.{cell; premise = []; loc}, None) neg_cns)
