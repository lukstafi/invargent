(** Native numeric sort over {!Sort.S} and {!Sort.NUM} (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Aux
open Defs
open Terms

(* Limits the work of explaining one refusal. *)
let clash_checks = 5_000

let abduction_failed_msg = NumLogic.abduction_failed_msg

module type ENV = sig
  val env : unit -> NumEnv.t
end

let rec trim_atoms unneeded kept = function
  | [] -> List.rev kept
  | a :: rest ->
    if unneeded a (List.rev_append kept rest) then trim_atoms unneeded kept rest
    else trim_atoms unneeded (a :: kept) rest

let dropped_atoms raw kept =
  let remove_one x xs =
    let rec aux acc = function
      | [] -> None
      | y :: ys when NumDefs.eq_atom x y -> Some (List.rev_append acc ys)
      | y :: ys -> aux (y :: acc) ys in
    aux [] xs in
  let rec aux remaining acc = function
    | [] -> List.rev acc
    | a :: rest ->
      match remove_one a remaining with
      | Some remaining' -> aux remaining' acc rest
      | None -> aux remaining (a :: acc) rest in
  aux kept [] raw

module Make
    (Prim : Sort.NUM
       with type state = NumLogic.state
        and type size_limit = NumDefs.size_limit)
    (E : ENV) = struct
  let check_premise = false
  let sort = Num_sort
  let handles_sort = is_numeric_sort

  type atom = NumDefs.atom
  type formula = atom list
  type state = NumLogic.state

  let empty_state = Prim.empty_state
  let part sep = sep.cnj_num

  let sort_formula =
    Aux.map_some (function A (Num_atom a) -> Some a | _ -> None)

  let of_homogeneous = NumLogic.sort_formula

  let project f =
    of_homogeneous (List.filter (fun a -> handles_sort (atom_sort a)) f)

  let formula_of_sort = NumLogic.formula_of_sort
  let hvsubst_formula sb = List.map (NumDefs.hvsubst_atom sb)

  let prim_satisfiable_exn ?max_rows ?state f =
    match Prim.satisfiable ?max_rows ?state f with
    | Right st -> st
    | Left e -> raise e

  let satisfiable_sorted f =
    let env = E.env () in
    Aux.is_right (Prim.satisfiable f) &&
    NumLogic.satisfiable_sorted ~max_rows:env.knobs.search_max_rows f

  let finite_equiv = None
  let make_cmp q_ops = Some (NumLogic.make_cmp q_ops)

  let satisfiable ?charge_label ?state f =
    match charge_label with
    | None -> Prim.satisfiable ?state f
    | Some label ->
      let env = E.env () in
      try
        NumLogic.satisfiable_charged
          ~charge:(NumEnv.traced_row_charge env label) ?state f
      with NumLogic.Projection_limit _ -> Aux.Left Sort.Charge_limit

  let implies_cnj state f = Prim.implies_cnj state f

  type facts = {
    state : state;
    known : VarSet.t;  (* the variables of [state] *)
    assumed : VarSet.t;  (* those of the premises and choices behind it *)
  }

  let forced_clash ?(checks = clash_checks) ?(arms_live = false)
      ?(q = Defs.empty_q) ?(params = VarSet.empty) brs =
    let left = ref checks in
    let check run =
      decr left;
      if !left < 0 then raise (NumLogic.Projection_limit NumDefs.Enumeration);
      run ~max_rows:1000 in
    let ran_out = function
      | Prim.Projection_limit _ | NumLogic.Projection_limit _
      | Prim.Nonlinear_elimination | NumLogic.Nonlinear_elimination
      | NumDefs.Coefficient_overflow _ -> true
      | _ -> false in
    let satisfiable ?state f =
      check (fun ~max_rows -> Prim.satisfiable ~max_rows ?state f) in
    let independent u v =
      match q.cmp_v u v with
      | Left_of -> true
      | Same_quant | Right_of -> u <> v && q.uni_v u
      | Same_params -> false in
    (* A pattern binds an index of its own, [v], and its premise equates [v]
       with the index [t] of the value matched. What an arm concludes holds for
       every [v], so also for the one that is [t], unless [t] depends on [v].
       What is [assumed], an earlier choice included, has to stay true for that
       [v]. *)
    let binds {known; assumed; _} = function
      | NumDefs.Lin (1, 1, v), t ->
        not (VarSet.mem v known || VarSet.mem v params) && q.uni_v v &&
        VarSet.for_all (fun u -> independent u v) assumed &&
        (match t with
         | NumDefs.Cst (_, 1) -> true
         | NumDefs.Lin (1, 1, u) -> var_sort u = var_sort v && independent u v
         | _ -> false)
      | _ -> false in
    let implied state prem =
      prem = [] || check (fun ~max_rows -> Prim.implies_cnj ~max_rows state prem) in
    (* What is known where the premise holds, or [None] when it need not hold. *)
    let assume facts prem =
      if implied facts.state prem then Some facts else
        let rec choose facts bound rest = function
          | (NumDefs.Eq (t1, t2, _) as atom) :: prem
            when binds facts (t1, t2) || binds facts (t2, t1) ->
            let vs = NumDefs.fvs_atom atom in
            choose {facts with known = VarSet.union vs facts.known;
                               assumed = VarSet.union vs facts.assumed}
              (atom :: bound) rest prem
          | atom :: prem -> choose facts bound (atom :: rest) prem
          | [] -> facts, bound, rest in
        let facts, bound, rest = choose facts [] [] prem in
        if bound = [] then None else
          match satisfiable ~state:facts.state bound with
          | Right state when implied state rest -> Some {facts with state}
          | Right _ | Left (Contradiction _) -> None
          | Left exn -> raise exn in
    let same_premise prem prem' =
      prem == prem' ||
      NumDefs.subformula prem prem' && NumDefs.subformula prem' prem in
    (* The conclusions reached when they contradict each other, or [] when no
       contradiction follows. Raises an exception of [ran_out] otherwise. *)
    let rec clash facts used waiting =
      (* The calls of one arm have the same premise. *)
      let decided = ref [] in
      let facts, split = List.fold_left_map (fun facts (prem, _ as goal) ->
          let facts, holds = match List.find_opt (fun (prem', _) -> same_premise prem prem') !decided with
            | Some (_, holds) -> facts, holds
            | None ->
              let extended = assume facts prem in
              let holds = extended <> None in
              decided := (prem, holds) :: !decided;
              Option.value ~default:facts extended, holds in
          facts, if holds then Left goal else Right goal) facts waiting in
      let forced, waiting = partition_choice split in
      if forced = [] then [] else
        let used = forced @ used and atoms = List.map snd forced in
        match satisfiable ~state:facts.state atoms with
        | Right state ->
          let known = VarSet.union facts.known (NumDefs.fvs_formula atoms) in
          clash {facts with state; known} used waiting
        | Left (Contradiction _) -> used
        | Left exn -> raise exn in
    let clash ~start goals = clash start [] goals in
    let where goals =
      List.fold_left (fun where (_, atom) ->
          let loc = NumDefs.atom_loc atom in
          (* An atom of a call is located at the callee's declaration. Point at
             the call. *)
          List.fold_left (fun where (beg_pos, end_pos) ->
              loc_union where
                {(make_loc beg_pos end_pos) with call_guards = loc.call_guards})
            (if loc.call_guards = [] then loc_union where loc else where)
            (guard_calls loc)) dummy_loc goals in
    let goals = concat_map (fun (prem, concl) ->
        List.map (fun atom -> prem, atom) concl) in
    (* Without a place it stays [dummy_loc], which the callers compare it with. *)
    let proved where needed =
      if where = dummy_loc then where
      else {where with clash = Some {needed; bound = []}} in
    let explain ~start used =
      match trim_atoms (fun _ others -> clash ~start others <> []) [] used with
      | needed ->
        let places = List.sort_uniq compare (List.filter_map (fun (_, atom) ->
            let loc = NumDefs.atom_loc atom in
            if loc = dummy_loc || loc.call_guards <> [] then None
            else Some (loc.beg_pos, loc.end_pos)) needed) in
        Some (proved (where needed) places)
      | exception exn when ran_out exn ->
        Some (proved {(where used) with call_guards = []} []) in
    (* The search sets an arm aside, and lets it be dead, where the conclusions
       of the others contradict its premise. Every other arm has to be live
       (#1202). An arm whose premise has extrema is several cases there, which
       can be set aside one by one, so nothing is claimed about it. *)
    let consistent = ref [[]] in
    let clash_in_arm (prem, _ as br) =
      let linear = List.for_all (function
          | NumDefs.Eq _ | NumDefs.Leq _ -> true
          | NumDefs.Opti _ | NumDefs.Subopti _ -> false) prem in
      if not linear || List.exists (same_premise prem) !consistent then None else
        match satisfiable prem with
        | Left (Contradiction _) -> None
        | Left exn -> raise exn
        | Right state ->
          let vs = NumDefs.fvs_formula prem in
          let start = {state; known = vs; assumed = vs} in
          match clash ~start (goals brs) with
          | [] -> consistent := prem :: !consistent; None
          | used ->
            let set_aside = clash ~start (goals (List.filter ((!=) br) brs)) <> [] in
            if set_aside then None else Some (start, used) in
    match
      if arms_live then find_map clash_in_arm brs
      else
        let start = {state = Prim.empty_state; known = VarSet.empty; assumed = VarSet.empty} in
        match clash ~start (goals brs) with
        | [] -> None
        | used -> Some (start, used)
    with
    | exception exn when ran_out exn -> None
    | None -> None
    | Some (start, used) -> explain ~start used

  let holds ?cmp_v q avs (state : state) cnj : state =
    let cmp_v = match cmp_v with Some c -> c | None -> NumLogic.make_cmp q in
    let cmp_w = NumLogic.order_rows cmp_v in
    let eqs, ineqs, optis, suboptis = NumLogic.rekey_state ~cmp_v ~cmp_w state in
    let state, _, _, _, _ =
      NumLogic.solve_scoped ~use_quants:(NumLogic.Fail_viol avs)
        ~eqs ~ineqs ~optis ~suboptis ~cnj ~cmp_v ~cmp_w q.uni_v in
    state

  let abductive_holds ?cmp_v q ~bvs (state : state) cnj =
    let cmp_v = match cmp_v with Some c -> c | None -> NumLogic.make_cmp q in
    let cmp_w = NumLogic.order_rows cmp_v in
    let eqs, ineqs, optis, suboptis = NumLogic.rekey_state ~cmp_v ~cmp_w state in
    let state, _, _, _, quant_viol_cnj =
      NumLogic.solve_scoped ~use_quants:(NumLogic.Store_viol bvs)
        ~eqs ~ineqs ~optis ~suboptis ~cnj ~cmp_v ~cmp_w q.uni_v in
    state, NumLogic.expand_formula quant_viol_cnj

  let separate_subst q ?avoid ?keep_uni ?no_csts ?keep ?bvs ~apply f =
    let sb, nsb, rem =
      NumSubst.separate_subst q ?no_csts ?avoid ?keep ?keep_uni ?bvs ~apply f in
    let rem =
      if apply then List.map (NumDefs.nsubst_atom nsb) rem else rem in
    sb, rem

  let transitive_cl = NumSubst.transitive_cl

  let solved_form q ~keep ~bvs f =
    NumSubst.solved_form (E.env ()) q ~keep ~bvs f

  let simplify q ?keepvs ?localvs ?guard elimvs cnj =
    NumPrune.simplify (E.env ()) q ?keepvs ?localvs ?guard elimvs cnj

  let prune_redundant q ?localvs ?guard ~initstep f =
    NumPrune.prune_redundant (E.env ()) q ~allow_weakening:initstep
      ?localvs ?guard ~initstep f

  let negation_elim q ~bvs ~upward_of:_ ~verif_cns negs =
    NumNeg.negation_elim
      ~satisfiable:(fun ?state f -> Prim.satisfiable ?state f)
      ~implies_cnj:(fun st f -> Prim.implies_cnj st f)
      (E.env ()) q ~bvs ~verif_cns negs

  (* Run branch abduction with its nested split/unsplit-fallback and
     constant-premise retries, all sharing [ctx]. *)
  let run_abd_core (ctx : NumEnv.ctx) ~on_joint_stop q ~bvs ?(rigid_params = VarSet.empty) ?(rigid_implied = fun _ -> false) ~xbvs ~orig_ren
      ~upward_of ~nonparam_vars ~required ~discard ~iter_no ?site ?caller_checks
      ~round_int brs =
    let env = ctx.env in
    let knobs = env.knobs in
    let run_split ~kept_dead ~kept_dead_budget split fixed_for =
      NumAbdBranches.abd_branches ctx ~on_joint_stop ~round_int
        ~kept_dead ~kept_dead_budget ~split fixed_for q ~bvs ~rigid_params ~rigid_implied ~xbvs
        ~orig_ren ~upward_of ~nonparam_vars ~discard ?caller_checks brs in
    let run retry_kind fixed_for =
      let pre_split_deadcode = ctx.flags.deadcode in
      let split = ref true and kept_dead = ref false and kept_dead_budget = ref None in
      match run_split ~kept_dead ~kept_dead_budget split fixed_for with
      | ans ->
        let retry_budget = match NumEnv.retry_pool_usage ctx with
          | Some _ as b -> b
          | None -> !kept_dead_budget in
        env.on_event
          (NumEnv.Abd {
              iter_no; site; retry = retry_kind;
              split = (if !split then NumEnv.Split else NumEnv.Unsplit);
              kept_dead = !kept_dead; round_int; retry_budget;
            });
        ans
      | exception (Suspect _ as e)
        when !split && NumEnv.strategy_on env Unsplit_retry ->
        let split_flags = NumEnv.save_flags ctx in
        let keep_split_failure () = NumEnv.restore_flags ctx split_flags in
        ctx.flags.deadcode <- pre_split_deadcode;
        let unsplit_kept_dead = ref false in
        let unsplit () =
          let ans = run_split ~kept_dead:unsplit_kept_dead
              ~kept_dead_budget:(ref None) (ref false) fixed_for in
          env.on_event
            (NumEnv.Abd {
                iter_no; site; retry = retry_kind;
                split = NumEnv.Unsplit_fallback;
                kept_dead = !unsplit_kept_dead; round_int;
                retry_budget = NumEnv.retry_pool_usage ctx;
              });
          ans in
        try
          match NumEnv.with_retry_pool ctx ~kind:"unsplit-fallback"
                  ~limit:knobs.abd_timeout_count unsplit with
          | Some ans -> ans
          | None -> keep_split_failure (); raise e
        with
        | Suspect _ | Contradiction _ ->
          if split_flags.num_timeout || split_flags.num_candidates
             || NumEnv.hit_abd_budget ctx then
            keep_split_failure ();
          raise e
        | NumLogic.Projection_limit _ | Prim.Projection_limit _ ->
          keep_split_failure (); raise e
        | NumDefs.Coefficient_overflow _ ->
          keep_split_failure (); raise e
        | exn ->
          keep_split_failure (); raise exn in
    match
      (try run NumEnv.Direct (fun _ -> NumLogic.MonMap.empty)
       with Suspect _ as first ->
         let exhausted = ref false in
         let first_flags = NumEnv.save_flags ctx in
         let attempt f =
           try f () with
           | Contradiction _ | Suspect _
           | NumLogic.Projection_limit _ | Prim.Projection_limit _ -> None
           | NumDefs.Coefficient_overflow _ -> None in
         let retry retry_kind fixed_for =
           NumEnv.strategy_mark env Fixed_for_retry;
           let kind = match retry_kind with
             | NumEnv.Const_global -> "const-retry-global"
             | NumEnv.Const_local -> "const-retry-local"
             | NumEnv.Direct -> assert false in
           attempt (fun () ->
               match NumEnv.with_retry_pool ctx ~kind
                       ~limit:knobs.abd_timeout_count (fun () -> run retry_kind fixed_for) with
               | Some answer -> Some answer
               | None -> exhausted := true; None) in
         let give_up () =
           ctx.flags.num_timeout <- first_flags.num_timeout || !exhausted;
           ctx.flags.num_fail <- first_flags.num_fail;
           ctx.flags.num_candidates <- first_flags.num_candidates;
           raise first in
         if not (env.strategy_enabled Fixed_for_retry) then give_up ();
         let given = concat_map (function _, _, [], c -> c | _ -> []) brs in
         let used = vars_of_map (fun (_, _, d, _) -> NumDefs.fvs_formula d) brs in
         if VarSet.is_empty used then give_up ();
         let providers = map_some (function
             | _, _, (_ :: _ as d), (_ :: _ as c) -> Some (List.length d, d, c)
             | _ -> None) brs in
         let guards = lazy (unique_sorted (List.map (fun (_, _, d, _) -> d) brs)) in
         let has_candidate =
           given <> [] ||
           (providers <> [] &&
            List.exists (fun d ->
                let size = List.length d in
                List.exists (fun (n, p, _) -> n < size && NumDefs.subformula p d) providers)
              (Lazy.force guards)) in
         if not has_candidate then give_up ();
         let constants vars cnj =
           NumEnv.with_guard_probe env Fixed_for_retry (fun () ->
               attempt (fun () ->
                   let eqs, _, _, _ =
                     NumLogic.satisfiable_case_charged
                       ~charge:(NumEnv.search_row_charge env "abd.retry_constants")
                       (fun _ _ -> true) cnj in
                   Some (NumLogic.MonMap.filter (fun m (vs, _, _) ->
                       match NumLogic.Coord.as_var m with
                       | Some v -> vs = [] && VarSet.mem v vars
                       | None -> false) eqs))) in
         let global = match constants used given with
           | None -> give_up () | Some fixed -> fixed in
         let result = if NumLogic.MonMap.is_empty global then None else
             retry NumEnv.Const_global (fun _ -> global) in
         match result with
         | Some answer -> answer
         | None ->
           if providers = [] then give_up ();
           let local = map_some (fun d ->
               let size = List.length d in
               let supplied = concat_map (fun (n, p, c) ->
                   if n < size && NumDefs.subformula p d then c else []) providers in
               if supplied = [] then None else
                 match constants (NumDefs.fvs_formula d) (given @ d @ supplied) with
                 | Some fixed
                   when not (NumLogic.MonMap.for_all
                               (fun m _ -> NumLogic.MonMap.mem m global) fixed) ->
                   Some (d, fixed)
                 | _ -> None) (Lazy.force guards) in
           if local = [] then give_up ();
           let fixed_for d = try List.assoc d local with Not_found -> global in
           match retry NumEnv.Const_local fixed_for with
           | Some answer -> answer | None -> give_up ())
    with
    | answer -> answer
    | exception (NumLogic.Projection_limit NumDefs.Rows
                 | Prim.Projection_limit NumDefs.Rows) ->
      if required then
        Option.iter (fun (b : NumEnv.guard_hooks) -> b.projection_exhausted ()) env.guard;
      let loc = List.fold_left (fun loc (_, _, prem, concl) ->
          List.fold_left (fun loc atom -> loc_union loc (NumDefs.atom_loc atom))
            loc (prem @ concl))
          dummy_loc brs in
      raise (NoAnswer (Num_sort, NumLogic.abd_projection_limit_msg, None, loc))

  (* Whether a precondition with the parameter [v] may mention [u], an
     existential quantified outside the scopes that enclose [v]. In
     [let w = pick () in let rec h y = ...], the index of [w] is quantified
     within the constraint of [pick ()] (#1241). The prefix chooses [u] first,
     and [u] depends on none of the universals [unis] that is out of scope at
     [v], such as the index of a package that the definition of [w] opened. *)
  let outer_witness q (call : Sort.abd_call) unis u v =
    not (q.uni_v u) && not (VarSet.mem u call.bvs) && q.cmp_v u v = Left_of
    && List.exists (fun (p, params) ->
        VarSet.mem v params && not (Problem.Pred.is_postcond p)) call.xbvs
    && VarSet.for_all (fun x -> not (call.upward_of x u) || call.upward_of x v) unis

  let abd ~(settings : Settings.t) q (call : Sort.abd_call) ~discard ~negatives brs =
    let env = E.env () in
    let ctx = NumEnv.new_ctx ~under_contract:call.under_contract
        ~nodeadcode:settings.nodeadcode env in
    let bvs = call.bvs in
    let xbvs = List.map (fun (p, vs) -> Problem.Pred.id p, vs) call.xbvs in
    let verif_brs_num =
      List.map (fun (is_nonrec, chi_pos, prem, concl) ->
          is_nonrec,
          List.map (fun (p, rn) -> Problem.Pred.id p, rn) chi_pos,
          prem, concl) brs in
    let rigid_implied =
      if VarSet.is_empty call.rigid_params then (fun _ -> false)
      else
        let rigid_prems =
          List.filter_map (fun (_, _, prem, concl) ->
              if VarSet.disjoint call.rigid_params
                   (VarSet.union (NumDefs.fvs_formula prem) (NumDefs.fvs_formula concl))
              then None
              else Some (List.filter (fun a ->
                  VarSet.subset (NumDefs.fvs_atom a) call.rigid_params) prem))
            verif_brs_num
          @ List.filter_map (fun Sort.{cell = cnj; _} ->
              if VarSet.disjoint call.rigid_params (NumDefs.fvs_formula cnj) then None
              else Some (List.filter (fun a ->
                  VarSet.subset (NumDefs.fvs_atom a) call.rigid_params) cnj))
            negatives in
        let common = match rigid_prems with
          | [] -> []
          | first :: rest ->
            List.filter (fun a ->
                List.for_all (fun p ->
                    List.exists (fun b -> NumDefs.eq_atom a b) p) rest)
              first in
        if common = [] then (fun _ -> false)
        else
          let cmp_v = NumLogic.make_cmp q in
          let cmp_w = NumLogic.order_rows cmp_v in
          let charge = NumEnv.search_row_charge env "abd.rigid_precond" in
          let states =
            try
              let eqn, ineqn, optis, suboptis =
                NumLogic.split_flatten ~cmp_v common in
              let d_eqs, d_ineqs, d_optis, d_suboptis =
                NumLogic.solve ~charge ~eqn ~ineqn ~optis ~suboptis
                  ~cmp_v ~cmp_w q.uni_v in
              let arms =
                if d_optis = [] && d_suboptis = [] then [[]]
                else if List.length d_optis + List.length d_suboptis <= 4 then
                  NumLogic.choices ~cost:NumLogic.choice_expansion_cost ~charge
                    ~cmp_v ~intro_cho_ineq:false
                    d_optis d_suboptis
                else [[]] in
              Aux.map_some (fun arm ->
                  let o_eqn, o_ineqn, _, _ = NumLogic.split_formula arm in
                  try
                    let eqs, ineqs, _, _ =
                      NumLogic.solve ~charge ~eqs:d_eqs ~ineqs:d_ineqs
                        ~eqn:o_eqn ~ineqn:o_ineqn ~cmp_v ~cmp_w q.uni_v in
                    Some (eqs, ineqs)
                  with Terms.Contradiction _ -> None)
                arms
            with Terms.Contradiction _ | NumLogic.Projection_limit _ -> [] in
          if states = [] then (fun _ -> false)
          else
            let local_charge () = NumEnv.counted_row_charge env 256 in
            let holds_leq (eqs, ineqs) w =
              let w' = NumLogic.subst_w ~cmp_v eqs w in
              NumLogic.taut_w false w'
              || (let charge = local_charge () in
                  try NumLogic.implies_ineq ~charge ~cmp_v ~cmp_w ineqs w'
                  with NumLogic.Projection_limit _ -> false) in
            let holds_eq (eqs, ineqs) w =
              let w' = NumLogic.subst_w ~cmp_v eqs w in
              NumLogic.zero_p w'
              || (let charge = local_charge () in
                  try
                    NumLogic.implies_ineq ~charge ~cmp_v ~cmp_w ineqs w'
                    && NumLogic.implies_ineq ~charge ~cmp_v ~cmp_w ineqs
                         (NumLogic.mult (Num.num_of_int (-1)) w')
                  with NumLogic.Projection_limit _ -> false) in
            let cache : (int * ((NumLogic.mon * string) list * string) list, bool) Hashtbl.t =
              Hashtbl.create 64 in
            let key_w (vs, c, _) =
              List.map (fun (m, k) -> m, Num.string_of_num k) vs,
              Num.string_of_num c in
            let key_of = function
              | NumLogic.Leq_w w -> 0, [key_w w]
              | NumLogic.Eq_w w -> 1, [key_w w]
              | NumLogic.Subopti_w (w1, w2) -> 2, [key_w w1; key_w w2]
              | NumLogic.Opti_w (w1, w2) -> 3, [key_w w1; key_w w2] in
            fun a ->
              let k = key_of a in
              match Hashtbl.find_opt cache k with
              | Some res -> res
              | None ->
                (* A candidate comes sorted by the branch's order. Two orders
                   can place incomparable variables differently. *)
                let sorted = NumLogic.norm_w ~cmp_v in
                let res =
                  match a with
                  | NumLogic.Leq_w w ->
                    let w = sorted w in
                    List.for_all (fun st -> holds_leq st w) states
                  | NumLogic.Eq_w w ->
                    let w = sorted w in
                    List.for_all (fun st -> holds_eq st w) states
                  | NumLogic.Subopti_w (w1, w2) ->
                    let w1 = sorted w1 and w2 = sorted w2 in
                    List.for_all (fun st -> holds_leq st w1 || holds_leq st w2) states
                  | NumLogic.Opti_w (w1, w2) ->
                    let w1 = sorted w1 and w2 = sorted w2 in
                    List.for_all (fun st ->
                        holds_leq st w1 && holds_leq st w2
                        && (holds_eq st w1 || holds_eq st w2)) states in
                if Hashtbl.length cache < 512 then Hashtbl.add cache k res;
                res in
    let run_body () =
      let brs_num = List.filter (fun (_, _, _, concl) -> concl <> []) verif_brs_num in
      let all_input a =
        let vs = NumDefs.fvs_atom a in
        not (VarSet.is_empty vs) &&
        VarSet.for_all (fun v -> VarSet.mem v bvs || q.uni_v v) vs in
      let still_excludes ~sat guards full =
        let unsat atoms guard = not (is_right (sat (atoms @ guard))) in
        let excluded = List.filter (unsat full) guards in
        fun atoms -> List.for_all (unsat atoms) excluded in
      let at_call atoms (i, rn) =
        let vars = try List.assoc i xbvs with Not_found -> VarSet.empty in
        map_some (fun atom ->
            let vs = NumDefs.fvs_atom atom in
            if VarSet.is_empty vs || not (VarSet.subset vs vars) then None
            else Some (NumDefs.hvsubst_atom rn atom)) atoms in
      let satisfies_checks ~extend ~impl state checks =
        List.for_all (fun (prem, concl) ->
            try impl (extend state prem) concl
            with Contradiction _ -> true) checks in
      let interface_redundant ~sat_local ~impl a atoms =
        let vs = NumDefs.fvs_atom a in
        List.for_all (fun (_, scope) ->
            not (VarSet.subset vs scope) ||
            let local = List.filter (fun x -> VarSet.subset (NumDefs.fvs_atom x) scope) atoms in
            impl (sat_local local) [a]) xbvs in
      let integer_linear = function
        | (NumDefs.Eq _ | NumDefs.Leq _) as atom ->
          VarSet.for_all (fun v -> var_sort v = Int_sort) (NumDefs.fvs_atom atom)
        | _ -> false in
      let concluded_under ?(strict = false) prem =
        concat_map
          (fun (_, _, prem2, concl2) ->
             if NumDefs.subformula prem2 prem &&
                (not strict || not (NumDefs.subformula prem prem2))
             then concl2 else [])
          verif_brs_num in
      let neg_num ?(skip_refuted = false) ~stage ans_num =
        if negatives = [] then [], [], 0, 0
        else
          (* [live_brs] leaves out a dead branch, whose conclusion no answer
             need prove. *)
          let live_brs, verif_cns_num =
            List.split @@ map_some
              (fun (_, _, prem, concl) ->
                 let allconcl = concluded_under prem in
                 try
                   let full = prim_satisfiable_exn (ans_num @ prem @ allconcl) in
                   let prem_st =
                     if allconcl = [] then Lazy.from_val full
                     else lazy (
                       let enclosing = concluded_under ~strict:true prem in
                       prim_satisfiable_exn (ans_num @ prem @ enclosing)) in
                   Some ((prem, concl), (prem_st, full))
                 with Contradiction _ -> None)
              verif_brs_num in
          let sorted_live cnj =
            NumLogic.satisfiable_sorted ~max_rows:env.knobs.search_max_rows cnj in
          (* Every answer proves the conclusions of the branches around a
             negative one, so a cell that contradicts them needs no guard. *)
          let refuted_around (g : formula Sort.negative) =
            let around = concat_map (fun (prem, concl) ->
                if NumDefs.subformula prem g.premise then concl else [])
                live_brs in
            around <> [] && not (sorted_live (ans_num @ around @ g.cell)) in
          let needed =
            if skip_refuted
            then List.filter (fun g -> not (refuted_around g)) negatives
            else negatives in
          (* Guard synthesis spends the shared separator budget, so the retry
             does not repeat a proposal that leaves nothing out. *)
          if skip_refuted && List.compare_lengths needed negatives = 0
          then [], [], 0, 0
          else
          let neg_keep_vs = VarSet.union bvs call.rigid_params in
          (* Resolve lowered comparisons using premise and enclosing
             equations in this cell. A sibling equation such as [m = n] must not identify
             the inputs of two separate premise bounds. *)
          let premise_bounds (g : formula Sort.negative) =
            let premise = NumDefs.formula_inter g.premise g.cell in
            let bounds = List.filter (function NumDefs.Leq _ -> true | _ -> false) premise in
            if VarSet.subset (NumDefs.fvs_formula bounds) neg_keep_vs then bounds
            else
              let enclosing = concluded_under ~strict:true g.premise in
              let bindings = List.filter (function
                  | NumDefs.Eq _ as a -> not (VarSet.subset (NumDefs.fvs_atom a) neg_keep_vs)
                  | _ -> false) (premise @ NumDefs.formula_inter enclosing g.cell) in
              try
                let _, sb, _ = NumSubst.separate_subst q ~keep:neg_keep_vs
                    ~apply:false bindings in
                List.map (NumDefs.nsubst_atom sb) bounds
              with
              | NumLogic.Projection_limit _ | Contradiction _ -> bounds
              | NumDefs.Coefficient_overflow _ -> bounds in
          let num_neg_cns = map_some
              (fun (g : formula Sort.negative) ->
                 let elimvs = VarSet.diff (NumDefs.fvs_formula g.cell) neg_keep_vs in
                 let premise = premise_bounds g in
                 let last = VarSet.inter neg_keep_vs
                     (NumDefs.fvs_formula (g.premise @ premise)) in
                 let simplify last = snd (NumPrune.simplify env q ~last elimvs g.cell) in
                 try
                   let guard =
                     try simplify last with
                     | NumDefs.Coefficient_overflow _ when not (VarSet.is_empty last) ->
                       (* A different pivot can multiply two representable coefficients. *)
                       simplify VarSet.empty in
                   Some ({g with premise}, guard)
                 with Contradiction _ -> None)
              needed in
          let live_neg, dead_neg =
            let rec partition live dead = function
              | [] -> List.rev live, List.rev dead
              | (g, guard) :: rest ->
                (match Prim.satisfiable (ans_num @ guard) with
                 | Right st when sorted_live (ans_num @ g.Sort.cell) ->
                   let guard_st = if ans_num = [] then Some st else None in
                   partition ((g, guard, guard_st) :: live) dead rest
                 | _ ->
                   partition live ((g, guard) :: dead) rest) in
            partition [] [] num_neg_cns in
          let live_origs = List.map (fun (g, _, _) -> g.Sort.cell) live_neg in
          let live_raw =
            if live_neg = [] then []
            else
              NumNeg.negation_elim_pre_solved
                ~satisfiable:(fun ?state f -> Prim.satisfiable ?state f)
                ~implies_cnj:(fun st f -> Prim.implies_cnj st f)
                ~upward_of:call.upward_of
                ~rigid_params:call.rigid_params
                env q ~bvs ~verif_cns:verif_cns_num
                (List.map (fun (g, guard, st) -> {g with Sort.cell = guard}, st) live_neg) in
          let live_proposal =
            if live_raw = [] then []
            else
              let excludes =
                still_excludes ~sat:(fun f -> Prim.satisfiable f)
                  live_origs (ans_num @ live_raw) in
              let step1 =
                trim_atoms (fun a others ->
                    not (all_input a) && excludes (ans_num @ others))
                  [] live_raw in
              trim_atoms (fun a others ->
                  all_input a && excludes (ans_num @ others))
                [] step1 in
          let live_count = List.length live_neg
          and dead_count = List.length dead_neg in
          if env.traced () && num_neg_cns <> [] then (
            let kept = live_proposal in
            let dropped = dropped_atoms live_raw kept in
            env.on_event
              (NumEnv.Neg {
                  iter_no = call.round; site = Some call.trace_site; stage;
                  live = live_count; dead = dead_count; kept; dropped;
                }));
          live_proposal, live_origs, live_count, dead_count in
      let run_num_abd = not call.dissociate && not env.knobs.no_num_abduction in
      let proved_verif_brs_num, brs_num =
        if not run_num_abd then verif_brs_num, brs_num
        else
          let has_extremum =
            List.exists (function NumDefs.Opti _ | NumDefs.Subopti _ -> true | _ -> false) in
          let is_int_ineq = function
            | NumDefs.Leq _ as atom ->
              integer_linear atom && not (VarSet.is_empty (NumDefs.fvs_atom atom))
            | _ -> false in
          let hyps_under prem =
            concat_map
              (fun (_, _, prem2, concl2) ->
                 if not (NumDefs.subformula prem2 prem)
                 then []
                 else if NumDefs.subformula prem prem2 then
                   List.filter (function NumDefs.Eq _ -> true | _ -> false) concl2
                 else
                   List.filter (function NumDefs.Eq _ | NumDefs.Leq _ -> true | _ -> false) concl2)
              verif_brs_num in
          let charge = NumEnv.search_row_charge env "abd.prove_integer_goals" in
          let prove_integer_goals (nonrecursive_branch, chi_pos, prem, concl as br) =
            if has_extremum prem || not (List.exists is_int_ineq concl) then br, []
            else
              let hyps = prem @ hyps_under prem in
              (* R6: normalized integrality over the polynomial difference. *)
              let int_hyps =
                List.filter
                  (fun a -> NumDefs.is_integral_atom a || call.allow_fractional a)
                  hyps in
              if int_hyps = [] then br, []
              else
                try
                  match NumLogic.satisfiable_charged ~charge hyps with
                  | Left _ -> br, []
                  | Right rat_state ->
                    let unproved = List.filter (fun a ->
                        is_int_ineq a && not (NumLogic.implies_cnj_charged ~charge rat_state [a]))
                        concl in
                    if unproved = [] then br, []
                    else
                      match NumLogic.satisfiable_charged ~charge ~round_int:true int_hyps with
                      | Left _ -> br, []
                      | Right int_state ->
                        let proved = List.filter (fun a ->
                            NumLogic.implies_cnj_charged ~charge ~round_int:true int_state [a])
                            unproved in
                        if proved = [] then br, []
                        else if not (NumLogic.satisfiable_sorted_charged ~charge ~on_limit:false hyps)
                        then br, []
                        else
                          let kept = List.filter (fun a ->
                              not (List.exists (fun p -> p == a) proved))
                              concl in
                          (nonrecursive_branch, chi_pos, prem, kept), proved
                with
                | NumLogic.Projection_limit _ | NumLogic.Nonlinear_elimination -> br, []
                | NumDefs.Coefficient_overflow _ -> br, [] in
          let proved_verif, proved_lists =
            List.split (List.map prove_integer_goals verif_brs_num) in
          let proved = List.concat proved_lists in
          if env.traced () && proved <> [] then
            env.on_event
              (NumEnv.Proved {
                  iter_no = call.round; site = Some call.trace_site; goals = proved;
                });
          let pruned_brs =
            List.fold_right2
              (fun (_, _, _, orig_concl) proved_br acc ->
                 if orig_concl <> [] then proved_br :: acc else acc)
              verif_brs_num proved_verif [] in
          proved_verif, pruned_brs in
      let live_proposal, live_origs, live_count, dead_count =
        if call.neg_before_abd then neg_num ~stage:"search" []
        else [], [], 0, 0 in
      let find_clash ?arms_live () =
        forced_clash ?arms_live ~q ~params:(VarSet.union bvs call.rigid_params)
          (List.map (fun (_, _, prem, concl) -> prem, concl) brs_num) in
      (* Where a refusal is reported when the conclusions that hold in every
         case clash, or with [arms_live] those that hold in one arm. *)
      let at_clash ?(arms_live = false) blamed =
        let clash = match find_clash () with
          | Some _ as clash ->
            (* No answer exists, so a dead arm would not help (#1202). *)
            ctx.flags.deadcode <- false;
            clash
          (* The search assumes [live_proposal] in every arm, so it can also
             set aside an arm that the proposal contradicts. *)
          | None when arms_live && ctx.nodeadcode && live_proposal = [] ->
            find_clash ~arms_live ()
          | None -> None in
        match clash with
        | None -> blamed
        | Some where ->
          let at_limit = NumEnv.hit_abd_budget ctx in
          (* No answer keeps every arm live, so a larger limit would not help
             (#1159). *)
          NumEnv.clear_abd_flags ctx;
          if where = dummy_loc then blamed
          else if at_limit then where
          (* Without a call, the arm or definition that [blamed] covers
             says more than the few atoms that clash. *)
          else if where.call_guards = [] && blamed.call_guards = [] then
            (if blamed = dummy_loc then where else {blamed with clash = where.clash})
          else {blamed with shown = Some where} in
      let nvs, ans_num, used_search_neg =
        if not run_num_abd then [], [], []
        else
          try
            let caller_checks =
              if call.recover_caller && not call.any_negatives then
                Some (List.map (fun (_, _, prem, concl) -> prem, concl) proved_verif_brs_num)
              else None in
            let run_abd ?(required = true) ?(upward_of = call.upward_of) ~round_int neg_atoms =
              run_abd_core ctx ~on_joint_stop:settings.on_joint_stop q
                ~bvs ~rigid_params:call.rigid_params ~rigid_implied ~xbvs ~orig_ren:call.orig_ren ~upward_of
                ~nonparam_vars:call.nonparam_vars ?caller_checks ~required
                ~discard ~iter_no:call.round ~site:call.trace_site ~round_int
                ((true, [], [], neg_atoms) :: brs_num) in
            let saved_deadcode = ctx.flags.deadcode in
            let choose ?required ?upward_of proposal round_int =
              let nvs, ans_num = run_abd ?required ?upward_of ~round_int proposal in
              nvs, ans_num, proposal in
            let integer_goal = function
              | A (Num_atom atom) ->
                integer_linear atom && not (VarSet.is_empty (NumDefs.fvs_atom atom))
              | _ -> false in
            let integer_linear_problem neg_atoms =
              let linear = List.for_all integer_linear in
              linear neg_atoms &&
              List.for_all (fun (_, _, prem, concl) -> linear prem && linear concl)
                brs_num in
            let solve_with neg_atoms run_fn =
              try
                Ok (run_fn false)
              with
              | Suspect (goal, _) as first
                when List.exists integer_goal goal && integer_linear_problem neg_atoms ->
                let rational_flags = NumEnv.save_flags ctx in
                let rational_budget = NumEnv.hit_abd_budget ctx in
                let failed_deadcode = ctx.flags.deadcode in
                ctx.flags.deadcode <- saved_deadcode;
                NumEnv.clear_abd_flags ctx;
                let retry_budget = ref false in
                (match NumEnv.with_retry_budget ctx ~check:"abd.rounded_retry" (fun () ->
                     try Some (run_fn true)
                     with
                     | NoAnswer _ ->
                       retry_budget := true;
                       None
                     | Suspect _ | Contradiction _ ->
                       if NumEnv.hit_abd_budget ctx then retry_budget := true;
                       None) with
                 | Some (Some res) -> Ok res
                 | outcome ->
                   let budget_stopped =
                     rational_budget || !retry_budget || outcome = None in
                   ctx.flags.deadcode <- failed_deadcode;
                   NumEnv.restore_abd_flags ctx rational_flags;
                   Error (first, budget_stopped))
              | (Contradiction _ | Suspect _) as exn ->
                Error (exn, NumEnv.hit_abd_budget ctx) in
            let search ?required ?upward_of () =
              NumEnv.clear_abd_flags ctx;
              match solve_with live_proposal
                      (choose ?required ?upward_of live_proposal) with
              | Ok res -> res
              | Error (first, budget_stopped)
                when live_proposal <> [] && discard = [] && not budget_stopped ->
                let failed_flags = NumEnv.save_flags ctx in
                let retry proposal =
                  NumEnv.clear_abd_flags ctx;
                  ctx.flags.deadcode <- saved_deadcode;
                  try solve_with proposal
                        (choose ~required:false ?upward_of proposal)
                  with NoAnswer _ -> Error (first, true) in
                (* A guard for a cell that needs none can contradict the answer,
                   and then hides the guard that another cell needs (#1243). *)
                let needed, _, _, _ =
                  neg_num ~skip_refuted:true ~stage:"retry" [] in
                let guarded =
                  if needed = [] || NumDefs.subformula live_proposal needed
                  then Error (first, false)
                  else retry needed in
                let answer = match guarded with
                  | Ok _ -> guarded
                  | Error _ -> retry [] in
                (match answer with
                 | Ok res -> res
                 | Error _ ->
                   NumEnv.restore_flags ctx failed_flags;
                   raise first)
              | Error (first, _) -> raise first in
            (* The last retry: a precondition may mention an outer witness. *)
            let search_with_witnesses first =
              let branch_vars brs = vars_of_map (fun (_, _, prem, concl) ->
                  NumDefs.fvs_formula (prem @ concl)) brs in
              let vars = branch_vars brs_num in
              (* A branch without a goal and a negative cell can also mention
                 a universal that the witness depends on. *)
              let unis = VarSet.filter q.uni_v
                  (VarSet.union (branch_vars verif_brs_num)
                     (vars_of_map (fun neg ->
                          NumDefs.fvs_formula (neg.Sort.cell @ neg.premise)) negatives)) in
              let witness = outer_witness q call unis in
              if not (VarSet.exists (fun u ->
                  VarSet.exists (fun v -> not (call.upward_of u v) && witness u v) vars) vars)
              then raise first;
              let failed_flags = NumEnv.save_flags ctx in
              ctx.flags.deadcode <- saved_deadcode;
              let upward_of u v = call.upward_of u v || witness u v in
              match
                NumEnv.with_retry_budget ctx ~check:"abd.outer_witness"
                  (search ~required:false ~upward_of)
              with
              | Some res -> res
              | None | exception (NoAnswer _ | Suspect _ | Contradiction _) ->
                NumEnv.restore_flags ctx failed_flags;
                raise first in
            try search () with Suspect _ as first -> search_with_witnesses first
          with
          | Contradiction (sort, msg, tys, lc) when msg = NumLogic.contradictory_arm_msg ->
            raise (Contradiction (sort, msg, tys, at_clash lc))
          (* The search discards an arm where the conclusions of the others
             contradict its premise. If no answer exists even with dead arms,
             dead code is not the cause (#1478). The location then has a [clash],
             and [Infer] words the refusal. The flags stay, because they decide
             which retries follow. *)
          | Contradiction (sort, msg, tys, lc) as e when msg = NumLogic.discarded_arm_msg ->
            (match find_clash () with
             | Some where when where <> dummy_loc ->
               let lc = if lc = dummy_loc then where
                 else {lc with shown = Some where; clash = where.clash} in
               raise (Contradiction (sort, msg, tys, lc))
             | _ -> raise e)
          | Contradiction _ as e -> raise e
          | Suspect (cnj, lc) ->
            let blamed =
              if lc.call_guards = [] then lc else
              let atoms = map_some (function
                  | A (Num_atom atom) -> Some (guard_calls (NumDefs.atom_loc atom), atom)
                  | _ -> None) cnj in
              let ordinary, guarded = List.partition (fun (calls, _) -> calls = []) atoms in
              let ordinary = List.map snd ordinary in
              let satisfiable f = Prim.satisfiable ~max_rows:1000 f in
              try match satisfiable ordinary with
                | Left (Contradiction (_, _, _, where)) when where <> dummy_loc -> where
                | Left (Contradiction _) -> { lc with call_guards = [] }
                | Right _ ->
                  (match guard_calls lc with
                   | _ :: _ :: _ as calls ->
                     let fails_at call =
                       let local = List.filter_map (fun (uses, atom) ->
                           if uses = [call] then Some atom else None) guarded in
                       match satisfiable (ordinary @ local) with
                       | Left _ -> true
                       | Right _ -> false in
                     (match List.filter fails_at calls with
                      | [call] ->
                        { lc with call_guards = List.filter (fun (use, _, _) -> use = call) lc.call_guards }
                      | _ -> lc)
                   | _ -> lc)
                | _ -> lc
              with Prim.Projection_limit _ | NumLogic.Projection_limit _ -> lc in
            raise (NoAnswer (Num_sort, abduction_failed_msg, None,
                             at_clash ~arms_live:true blamed)) in
      let ans_num =
        if call.any_negatives || discard <> [] ||
           not (List.exists (function NumDefs.Subopti _ -> true | _ -> false) ans_num)
        then ans_num else
        let check_caller = call.recover_caller && env.strategy_enabled Recover_caller in
        let full = lazy (prim_satisfiable_exn ans_num) in
        let branch_checks =
          List.map (fun (_, uses, prem, concl) ->
              let holds = lazy (
                let obligations = concat_map (at_call ans_num) uses in
                if obligations = [] then [] else
                try
                  let state = prim_satisfiable_exn ~state:(Lazy.force full) prem in
                  List.filter (fun atom -> Prim.implies_cnj state [atom]) obligations
                with Contradiction _ -> []) in
              prem, concl, holds) proved_verif_brs_num in
        let sat_local cnj = prim_satisfiable_exn cnj
        and extend state prem = prim_satisfiable_exn ~state prem
        and impl state cnj = Prim.implies_cnj state cnj in
        let sufficient atoms =
          let state = sat_local atoms in
          let rec loop caller_vetoed = function
            | [] ->
              if caller_vetoed then (
                NumEnv.strategy_mark env Recover_caller;
                false)
              else true
            | (prem, concl, holds) :: rest ->
              let holds = if check_caller && not caller_vetoed then Lazy.force holds else [] in
              if concl = [] && holds = [] then loop caller_vetoed rest
              else
                match extend state prem with
                | exception Contradiction _ -> loop caller_vetoed rest
                | ext ->
                  if concl <> [] && not (impl ext concl) then false
                  else
                    let caller_vetoed =
                      caller_vetoed || (holds <> [] && not (impl ext holds)) in
                    loop caller_vetoed rest in
          loop false branch_checks in
        trim_atoms (fun a others ->
            match a with
            | NumDefs.Eq _ -> false
            | _ -> interface_redundant ~sat_local ~impl a others && sufficient others)
          [] ans_num in
      let nvs, ans_num =
        if not (call.neg_before_abd && run_num_abd) || used_search_neg = [] || discard <> []
        then nvs, ans_num
        else
          let max_rows = env.knobs.search_max_rows in
          let budget = ref env.knobs.abd_timeout_count in
          let exception Reval_budget in
          let spend () =
            if !budget <= 0 then raise Reval_budget;
            decr budget in
          let sat ?state cnj = spend (); Prim.satisfiable ~max_rows ?state cnj in
          let sat_exn ?state cnj = spend (); prim_satisfiable_exn ~max_rows ?state cnj in
          let impl state cnj = spend (); Prim.implies_cnj ~max_rows state cnj in
          let trace_answer final =
            if env.traced () then
              let dropped = dropped_atoms ans_num final in
              env.on_event
                (NumEnv.Neg {
                    iter_no = call.round; site = Some call.trace_site; stage = "answer";
                    live = live_count; dead = dead_count; kept = final; dropped;
                  }) in
          try
            match sat ans_num with
            | Left _ ->
              trace_answer ans_num;
              nvs, ans_num
            | Right full_state ->
              let excludes = still_excludes ~sat live_origs ans_num in
              let br_checks = List.map (fun (_, _, p, c) -> p, c) brs_num in
              let call_branches =
                map_some (fun (_, uses, prem, _) ->
                    if uses = [] then None else Some (uses, prem))
                  verif_brs_num in
              let call_states_for base_state =
                List.map (fun (uses, prem) ->
                    let prem_state =
                      match sat ~state:base_state prem with
                      | Right st -> Some st
                      | Left _ -> None in
                    uses, prem, prem_state)
                  call_branches in
              let call_branch_states = call_states_for full_state in
              let preserves_calls_for branch_states state cand =
                List.for_all (fun (uses, prem, full_prem_state_opt) ->
                    let obligations = concat_map (at_call cand) uses in
                    let holds =
                      match full_prem_state_opt with
                      | Some full_prem_state ->
                        List.filter (fun atom -> impl full_prem_state [atom]) obligations
                      | None -> obligations in
                    if holds = [] then true
                    else
                      try impl (sat_exn ~state prem) holds
                      with Contradiction _ -> true) branch_states in
              let preserves_calls state cand =
                preserves_calls_for call_branch_states state cand in
              let scope_checks =
                List.map (fun (_, scope) ->
                    let in_scope atoms =
                      List.filter (fun x -> VarSet.subset (NumDefs.fvs_atom x) scope) atoms in
                    let baseline = lazy (
                      let full_local = in_scope ans_num in
                      match sat full_local with
                      | Left _ -> None
                      | Right full_local_state ->
                        let local_excludes = still_excludes ~sat live_origs full_local in
                        let local_brs =
                          List.map (fun (prem, concl) ->
                              let held_opt =
                                match sat ~state:full_local_state prem with
                                | Right st ->
                                  Some (List.filter (fun c -> impl st [c]) concl)
                                | Left _ -> None in
                              prem, held_opt, concl) br_checks in
                        let local_calls = call_states_for full_local_state in
                        Some (local_excludes, local_brs, local_calls)) in
                    scope, in_scope, baseline)
                  xbvs in
              let sat_local cnj = sat_exn cnj
              and extend state prem = sat_exn ~state prem in
              let preserves_scopes removed state cand =
                List.for_all (fun x ->
                    not (impl state [x]) || interface_redundant ~sat_local ~impl x cand)
                  removed &&
                let changed_fvs =
                  List.filter (fun a -> not (List.exists (NumDefs.eq_atom a) cand)) ans_num @
                  List.filter (fun a -> not (List.exists (NumDefs.eq_atom a) ans_num)) cand
                  |> List.map NumDefs.fvs_atom in
                List.for_all (fun (scope, in_scope, baseline) ->
                    if not (List.exists (fun vs -> VarSet.subset vs scope) changed_fvs)
                    then true
                    else
                      match Lazy.force baseline with
                      | None -> true
                      | Some (local_excludes, local_brs, local_calls) ->
                        let cand_local = in_scope cand in
                        match sat cand_local with
                        | Left _ -> false
                        | Right local_state ->
                          local_excludes cand_local &&
                          List.for_all (fun (prem, held_opt, full_concl) ->
                              let needed = match held_opt with
                                | Some held -> held
                                | None -> full_concl in
                              if needed = [] then true
                              else
                                try impl (sat_exn ~state:local_state prem) needed
                                with Contradiction _ -> true) local_brs &&
                          preserves_calls_for local_calls local_state cand)
                  scope_checks in
              let sufficient_cand removed cand =
                match sat cand with
                | Left _ -> false
                | Right state ->
                  excludes cand &&
                  satisfies_checks ~extend ~impl state br_checks &&
                  preserves_calls state cand &&
                  preserves_scopes removed state cand in
              let stops_implying cur_state cand_state =
                List.exists (fun h ->
                    impl cur_state [h] && not (impl cand_state [h]))
                  used_search_neg in
              let init_implicated =
                let rec collect acc prev = function
                  | [] -> acc
                  | a :: rest ->
                    let others = List.rev_append prev rest in
                    let acc =
                      match sat others with
                      | Right st when stops_implying full_state st -> a :: acc
                      | _ -> acc in
                    collect acc (a :: prev) rest in
                try collect [] [] ans_num
                with Prim.Projection_limit _ | NumLogic.Projection_limit _ | Reval_budget -> [] in
              let relaxations = function
                | NumDefs.Eq (t1, t2, lc) as a ->
                  [([], [a]);
                   ([NumDefs.Leq (t1, t2, lc)], [NumDefs.Leq (t2, t1, lc)]);
                   ([NumDefs.Leq (t2, t1, lc)], [NumDefs.Leq (t1, t2, lc)])]
                | a -> [([], [a])] in
              let rec pass pred kept = function
                | [] -> List.rev kept
                | a :: rest ->
                  if not (pred a) then pass pred (a :: kept) rest
                  else
                    let cur = List.rev_append kept (a :: rest) in
                    try
                      let cur_state = sat cur in
                      let was_init = List.memq a init_implicated in
                      let rec try_relax = function
                        | [] -> pass pred (a :: kept) rest
                        | (repl, removed) :: more ->
                          let cand = List.rev_append kept (repl @ rest) in
                          let implicated =
                            match cur_state, sat cand with
                            | Right cs, Right cands ->
                              stops_implying cs cands || (repl = [] && was_init)
                            | _ -> false in
                          if implicated && sufficient_cand removed cand then
                            pass pred (List.rev_append repl kept) rest
                          else try_relax more in
                      try_relax (relaxations a)
                    with Prim.Projection_limit _ | NumLogic.Projection_limit _ | Reval_budget -> cur in
              let trimmed =
                let step1 = pass (fun a -> not (all_input a)) [] ans_num in
                pass all_input [] step1 in
              let try_reabduce (nvs_cur, ans_cur) dropped_pool reduced_neg =
                if dropped_pool = [] then nvs_cur, ans_cur
                else
                  try
                    match sat ans_cur with
                    | Left _ -> nvs_cur, ans_cur
                    | Right cur_state ->
                      if not (List.exists (fun h -> impl cur_state [h]) dropped_pool)
                      then nvs_cur, ans_cur
                      else
                        let saved = NumEnv.save_flags ctx in
                        let adopted = ref false in
                        let restore () =
                          NumEnv.restore_abd_flags ctx saved;
                          if not !adopted then ctx.flags.deadcode <- saved.deadcode in
                        Fun.protect ~finally:restore (fun () ->
                            try
                              let nvs_wo, ans_wo =
                                run_abd_core ctx ~on_joint_stop:settings.on_joint_stop q
                                  ~bvs ~rigid_params:call.rigid_params ~rigid_implied ~xbvs ~orig_ren:call.orig_ren ~upward_of:call.upward_of
                                  ~nonparam_vars:call.nonparam_vars ~required:false
                                  ~discard ~iter_no:call.round ~round_int:false
                                  ((true, [], [], reduced_neg) :: brs_num) in
                              let introduces_hidden_extremum =
                                List.exists (function
                                    | (NumDefs.Opti _ | NumDefs.Subopti _) as a ->
                                      not (all_input a) &&
                                      not (List.exists (NumDefs.eq_atom a) ans_cur)
                                    | _ -> false) ans_wo in
                              match sat ans_wo with
                              | Right st_wo
                                when not introduces_hidden_extremum &&
                                     excludes ans_wo &&
                                     preserves_calls st_wo ans_wo &&
                                     preserves_scopes ans_cur st_wo ans_wo &&
                                     impl cur_state ans_wo &&
                                     not (impl st_wo ans_cur) ->
                                adopted := true;
                                nvs_wo, ans_wo
                              | _ -> nvs_cur, ans_cur
                            with Contradiction _ | Suspect _ | NoAnswer _
                               | Prim.Projection_limit _ | NumLogic.Projection_limit _
                               | Reval_budget -> nvs_cur, ans_cur)
                  with Prim.Projection_limit _ | NumLogic.Projection_limit _ | Reval_budget ->
                    nvs_cur, ans_cur in
              let live_input, live_local = List.partition all_input used_search_neg in
              let nvs, trimmed = try_reabduce (nvs, trimmed) live_local live_input in
              trace_answer trimmed;
              nvs, trimmed
          with Prim.Projection_limit _ | NumLogic.Projection_limit _ | Reval_budget ->
            trace_answer ans_num;
            nvs, ans_num in
      let final_num =
        if not call.neg_before_abd then
          let live_post, _, _, _ = neg_num ~stage:"post" ans_num in
          live_post @ ans_num
        else if run_num_abd then ans_num
        else live_proposal @ ans_num in
      nvs, final_num in
    try
      let res = run_body () in
      Ok (res, NumEnv.solver_flags_of_ctx ctx)
    with (NoAnswer _ | Contradiction _ | Suspect _) as exn ->
      Error (exn, NumEnv.solver_flags_of_ctx ctx)

  let abd_core ~(settings : Settings.t) q ~bvs ?(rigid_params = VarSet.empty)
      ~xbvs ?(orig_ren = Hashtbl.create 4) ~upward_of ~nonparam_vars
      ?(required = true) ~discard ?(iter_no = 0) ?site ?(round_int = false) brs =
    let ctx = NumEnv.new_ctx ~nodeadcode:settings.nodeadcode (E.env ()) in
    let xbvs = List.map (fun (p, vs) -> Problem.Pred.id p, vs) xbvs in
    let brs = List.map (fun (is_pos, calls, prem, concl) ->
        is_pos,
        List.map (fun (p, sb) -> Problem.Pred.id p, sb) calls,
        prem, concl) brs in
    try
      let res =
        run_abd_core ctx ~on_joint_stop:settings.on_joint_stop q ~bvs
          ~rigid_params ~xbvs ~orig_ren ~upward_of ~nonparam_vars ~required
          ~discard ~iter_no ?site ~round_int brs in
      Ok (res, NumEnv.solver_flags_of_ctx ctx)
    with (NoAnswer _ | Contradiction _ | Suspect _) as exn ->
      Error (exn, NumEnv.solver_flags_of_ctx ctx)

  let disjelim q ?previous ~target_vs ~preserve ~bvs ~param_bvs ~guess ~initstep
      brs =
    try
      Ok (NumDisjElim.disjelim_indexed (E.env ()) q ?previous
            ~target_vs ~preserve ~bvs ~param_bvs ~guess ~initstep brs)
    with (NoAnswer _ | Contradiction _ | Suspect _) as exn ->
      Error (exn, empty_solver_flags)

  let converge q ?recover_caps ?localvs ?guard ?suppliers ~initstep c1 c2 =
    NumPrune.converge (E.env ()) q ?recover_caps ?localvs ?guard ?suppliers
      ~initstep c1 c2
end
