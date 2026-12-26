(** Stateless numeric query, projection, witness, and guard-refutation
    procedures over {!NumLogic} (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

open Defs
open NumDefs
open Num
open Aux
open NumLogic

(* Match upper bounds across a scalar opening. A disjunct can supply a
   candidate slope, but only the original formulas can certify a key. *)
let conditional_key ~scope ~key ~result ~admission ~post ~bands ~required loc =
  let cmp_v = compare and zero = Cst (0,1) in
  let has_in_composite v vs =
    List.exists (fun (m, _) -> Coord.degree m >= 2 && Coord.has_var v m) vs in
  let coeff v (vs,_,_) =
    if has_in_composite v vs then !/0
    else Option.value (List.assoc_opt (Coord.of_var v) vs) ~default:!/0 in
  let without v (vs,c,lc) = List.remove_assoc (Coord.of_var v) vs,c,lc in
  let upper phi =
    let rows = concat_map (function
        | Leq_w w -> [w]
        | Eq_w w -> [w; mult !/(-1) w]
        | Subopti_w (a,b) | Opti_w (a,b) -> [a;b])
        (flatten_formula ~cmp_v phi) in
    List.filter_map (fun w ->
        let c = coeff result w in
        if c >/ !/0 then Some (mult (minus_num !/1 // c) (without result w))
        else None) rows in
  let gap = Lin (1,1,Terms.fresh_num_var ()) in
  let positive loc a b = Leq (Add [b;gap],a,loc) in
  let charge = row_charge (Some 20000) in
  let attempts = ref 0 in
  let possible ~strict facts =
    charge 1;
    match satisfiable_charged ~charge facts with
    | Left _ -> false
    | Right state ->
      not strict || not (implies_cnj_charged ~charge state [Leq (gap,zero,loc)]) in
  let valid cell ~strict term =
    incr attempts;
    if !attempts > 128 then raise (Projection_limit Enumeration);
    let subst = List.map (NumDefs.subst_atom (fun _ _ t -> t)
                           (VarMap.singleton key (term,loc))) in
    let holds pre conclusion =
      List.for_all (fun a ->
          List.for_all (fun bad -> not (possible ~strict:true (pre @ bad)))
            (atom_violations positive a)) conclusion in
    let pre = admission @ cell in
    holds pre (subst admission) &&
    let opening = subst post @ pre in
    List.for_all (fun band -> not (possible ~strict (opening @ band))) bands &&
    holds opening required in
  try
    let bounds = upper required in
    let candidates = concat_map (fun cap ->
        let c = coeff key cap in
        if c =/ !/0 then [] else
        List.filter_map (fun bound ->
            charge 1;
            let w = mult (!/1 // c) (diff ~cmp_v bound (without key cap)) in
            if VarSet.subset (fvs_w w) scope && subsort_w key w
            then Some (expand_w w) else None)
          bounds) (upper post) |> unique_sorted in
    match List.find_opt (valid [] ~strict:false) candidates with
    | Some t -> Some (Terms.WParams [Terms.Alien (Terms.Num_term t)])
    | None ->
      (* A key-only arm of the outer postcondition can remove its other
         bound. Put the strict complement of that arm on the first cell. *)
      let guards = concat_map (function
          | Subopti (a,b,_) -> List.filter (fun t ->
              let vs = fvs_term t in
              VarSet.mem key vs && VarSet.subset vs scope) [a;b]
          | _ -> []) post |> unique_sorted in
      List.find_map (fun g ->
          match List.find_opt (valid [positive loc g zero] ~strict:true) candidates with
          | None -> None
          | Some yes ->
            Option.map (fun no -> Terms.WIfLt (zero,g,yes,no))
              (List.find_opt (valid [Leq (g,zero,loc)] ~strict:false) candidates)) guards
  with Projection_limit _ | Nonlinear_elimination | Terms.Contradiction _ -> None
     | Coefficient_overflow _ -> None

(* A countermodel either satisfies an opening's postcondition or violates
   an admission atom. Each strict violation gets the same positive slack:
   finitely many positive differences have a positive minimum. *)
let conditional_satisfiable_charged ~charge pre openings =
  let satisfiable = satisfiable_charged ~charge in
  let implies_cnj = implies_cnj_charged ~charge in
  let d = Terms.fresh_num_var () in
  let gap = Lin (1,1,d) and zero = Cst (0,1) in
  let positive loc a b = Leq (Add [b;gap],a,loc) in
  let violations = atom_violations positive in
  let rec possible state strict openings =
    charge 1;
    match openings with
    | [] -> not strict || not (implies_cnj state [Leq (gap,zero,dummy_loc)])
    | (admits,post)::rest ->
      let branch strict facts = match satisfiable ~state facts with
        | Left _ -> false | Right next -> possible next strict rest in
      branch strict post ||
      List.exists (fun atom -> not (implies_cnj state [atom]) &&
          List.exists (branch true) (violations atom)) admits in
  match satisfiable pre with Left _ -> false | Right state -> possible state false openings

let conditional_satisfiable ?max_rows pre openings =
  conditional_satisfiable_charged ~charge:(row_charge max_rows) pre openings

let project_single_cell ?max_rows ~vars ~admission phi =
  let charge = row_charge max_rows in
  let cells = project_exists_charged ~charge ~vars phi in
  let live = concat_map (fun cell ->
      match satisfiable_charged ~charge (admission @ cell) with
      | Left _ -> []
      | Right state when List.for_all is_linear_atom cell -> [cell, state]
      | Right state ->
        (* Elimination can leave an extremum on public coordinates. Its
           arms can supply facets of the linear cell we are looking for. *)
        let cases = ref [] in
        ignore (state_has_case ~charge (fun eqs bounds ->
            charge 1;
            let state = eqs, bounds, [], [] in
            cases := (formula_of_state state, state) :: !cases;
            false) state);
        !cases) cells in
  let entails cell = List.for_all (fun (_, state) ->
      charge (List.length cell);
      implies_cnj_charged ~charge state cell) live in
  match live with
  | [] -> None
  | _ ->
    let cells = List.map fst live in
    match List.find_opt entails cells with
    | Some _ as cell -> cell
    | None ->
      (* A facet of a convex union of linear cells comes from a boundary
         of one of the cells. Test coverage, since a gap may still remain. *)
      let rows = concat_map (function
          | Eq (a,b,loc) -> [Leq (a,b,loc); Leq (b,a,loc)]
          | Leq _ as a -> [a]
          | _ -> []) (List.concat cells) in
      let cell = List.filter (fun a -> entails [a]) (unique_sorted rows) in
      let impossible = [Leq (Cst (1,1), Cst (0,1), dummy_loc)] in
      if conditional_satisfiable_charged ~charge (admission @ cell)
          (List.map (fun c -> c, impossible) cells)
      then None else Some cell

(* At a final uncovered region the strict inequalities use one positive
   slack. For a fixed observation, feasibility persists as the slack tends
   to zero. Project all rational coordinates except the payload and slack.
   In a row a*r + b*d + c <= 0, the endpoint a*r+c=0 survives iff b<=0. *)
let integer_observation_possible ~slack ~result vars facts =
  let hidden = VarSet.remove slack (VarSet.remove result vars) in
  let tighten bounds (vs,c,lc as w) =
    if w_has_nonlinear w then raise Nonlinear_elimination;
    let strict = try List.assoc (Coord.of_var slack) vs >/ !/0 with Not_found -> false in
    let row = List.remove_assoc (Coord.of_var slack) vs,c,lc in
    let vs,c,_ = if strict then norm_by_lcd row else row in
    let a = try List.assoc (Coord.of_var result) vs with Not_found -> !/0 in
    (* After clearing denominators a*r+c is integral. *)
    let upper = if strict then minus_num c -/ !/1 else minus_num c in
    match intersect_integer_bound bounds (a,upper) with
    | Some l,Some h when l >/ h -> raise Not_found
    | bounds -> bounds in
  let rec fits bounds rows = try match rows with
    | [] -> true
    | Leq_w w :: rest -> fits (tighten bounds w) rest
    | Eq_w w :: rest -> fits (tighten (tighten bounds w) (mult !/(-1) w)) rest
    | Subopti_w (a,b) :: rest ->
      fits bounds (Leq_w a :: rest) || fits bounds (Leq_w b :: rest)
    | Opti_w (a,b) :: rest ->
      fits bounds (Eq_w a :: Leq_w b :: rest) || fits bounds (Leq_w a :: Eq_w b :: rest)
    with Not_found -> false in
  List.exists (fun cell -> fits (None,None) (flatten_formula ~cmp_v:compare cell))
    (project_exists ~vars:hidden facts)

(* Project onto integer coordinates before rounding. In a primitive row
   u+c <= 0, u is an integer linear form. At positive infinitesimal slack
   a positive slack coefficient makes the inequality strict. Rounding each
   such side gives a rational relaxation of the joint integer problem, and
   the bounded point cover excludes finite empty intersections without
   implied equalities. *)
let integer_tuple_possible ~max_rows ~slack ~coordinates vars facts =
  let visible = VarSet.add slack coordinates in
  let hidden = VarSet.diff vars visible in
  let rounded (vs,c,lc as w) =
    if w_has_nonlinear w then raise Nonlinear_elimination;
    let strict = try List.assoc (Coord.of_var slack) vs >/ !/0 with Not_found -> false in
    expand_w (round_integer_row ~strict (List.remove_assoc (Coord.of_var slack) vs,c,lc)) in
  let leq w = Leq (rounded w,Cst (0,1),dummy_loc) in
  let neg w = mult !/(-1) w in
  let sides = function
    | Leq_w w -> [leq w]
    | Eq_w w -> [leq w; leq (neg w)]
    | Subopti_w (a,b) -> [Subopti (rounded a,rounded b,dummy_loc)]
    | Opti_w (a,b) ->
      [leq a; leq b; Subopti (rounded (neg a),rounded (neg b),dummy_loc)] in
  let charge = row_charge (Some max_rows) in
  let budget = ref bounded_integer_cover_points in
  List.exists (fun cell ->
      let constraints = concat_map sides (flatten_formula ~cmp_v:compare cell) in
      try
        ignore (satisfiable_case_exn ~round_int:true
                  (bounded_integer_cell_possible ~charge ~budget) constraints);
        true
      with Terms.Contradiction _ -> false)
    (project_exists ~vars:hidden facts)

let int_coordinates = VarSet.filter (fun v -> var_sort v = Int_sort)

let sorted_point_possible ~max_rows ~slack state =
  if state_has_nonlinear state then raise Nonlinear_elimination;
  let facts = formula_of_state state in
  let vars = fvs_formula facts in
  let coordinates = int_coordinates vars in
  match VarSet.elements coordinates with
  | [] -> true
  | [result] -> integer_observation_possible ~slack ~result vars facts
  | _ -> integer_tuple_possible ~max_rows ~slack ~coordinates vars facts

let project_posts _ ~witnesses posts =
  concat_map (project_exists ~vars:witnesses) posts

let project_sorted_posts ~max_rows ~pre ~admissions slack ~witnesses posts =
  let integers,others = VarSet.partition (fun v -> var_sort v = Int_sort) witnesses in
  if VarSet.is_empty integers then project_posts slack ~witnesses posts else
  let admissions = if admissions = [] then [[]] else admissions in
  let integral cell = List.exists (fun admission ->
      match satisfiable (cell @ admission @ pre) with
      | Left _ -> false
      | Right state ->
        try sorted_point_possible ~max_rows ~slack state
        with Projection_limit _ -> true) admissions in
  concat_map (fun post ->
      let cells = project_exists ~vars:others post in
      if VarSet.is_empty (VarSet.inter integers (fvs_formula post)) then cells else
      (* A surviving cell still overapproximates the witnesses at each key. *)
      concat_map (project_exists ~vars:integers) (List.filter integral cells)) posts

type common_result =
  | Covered
  | Uncovered of { exact : bool; none_covered : bool }

(* Can an observation satisfy every typing of these arguments?
   First project the private package witnesses. A refuting tuple is admitted
   and violates every cell of that projection. Eliminate its coordinates,
   then look for an observation outside every projected refutation. *)
let check_common_result ~project ~realized ~keys ~witnesses ~admissions ~posts pre =
  let d = Terms.fresh_num_var () in
  let gap = Lin (1,1,d) and zero = Cst (0,1) in
  let nonpositive = [Leq (gap,zero,dummy_loc)] in
  let extend state facts = match satisfiable ~state facts with
    | Right next when not (implies_cnj next nonpositive) -> Some next
    | _ -> None in
  let positive lc a b = Leq (Add [b;gap],a,lc) in
  (* At d=0+, u+c*d > 0 means u>=0 when c>0, and u>0 otherwise.
     Apply the test after projecting the tuple: the admissible positive gaps
     may tend to zero with the observation. *)
  let positive_near_zero lc a b =
    match flatten ~cmp_v:compare (Leq (a,b,lc)) with
    | Leq_w (vs,c,lc) ->
      let slope = try List.assoc (Coord.of_var d) vs with Not_found -> !/0 in
      let bound = expand_w (List.remove_assoc (Coord.of_var d) vs,c,lc) in
      Leq ((if slope >/ !/0 then zero else gap),bound,lc)
    | _ -> assert false in
  let complements positive = concat_map (atom_violations positive) in
  match satisfiable pre with
  | Left _ -> Covered
  | Right initial ->
    let cells = project d ~witnesses posts in
    let failed_posts = List.map (complements positive) cells in
    let rec refutations state facts = function
      | [] -> lazy (LazCons (project_exists ~vars:keys facts,laznil))
      | choices::rest -> lazconcat_map (fun more -> match extend state more with
          | None -> laznil | Some next -> refutations next (more @ facts) rest)
          (laz_of_list choices) in
    let escape cell = complements positive_near_zero cell in
    (* An outer observation can use arbitrarily small positive slack. If
       its state cannot meet a cell at any positive slack, skip that cell. *)
    let rec uncovered accepts state = function
      | [] -> accepts state
      | cell::rest -> match extend state cell with
        | None -> uncovered accepts state rest
        | Some _ -> List.exists (fun facts -> match extend state facts with
            | None -> false | Some next -> uncovered accepts next rest) (escape cell) in
    (* Stop as soon as one refutation covers the whole guard. Otherwise
       retain the cells for the final joint coverage test. *)
    let exact = ref true in
    let realized state =
      if state_has_nonlinear state then raise Nonlinear_elimination;
      try realized ~slack:d state
      with
      | Projection_limit _ -> exact := false; true
      | Coefficient_overflow _ -> exact := false; true in
    let rec collect seen = function
      | lazy LazNil ->
        let seen = unique_sorted seen in
        if not (uncovered realized initial seen) then Covered
        else
          let none_covered =
            not (List.exists (fun cell ->
                match extend initial cell with
                | None -> false
                | Some state -> realized state) seen) in
          Uncovered { exact = !exact; none_covered }
      | lazy (LazCons (cells,tail)) ->
        if List.for_all (fun cell -> uncovered (fun _ -> true) initial [cell]) cells
        then collect (List.rev_append cells seen) tail
        else Covered in
    collect [] (refutations initial [] (admissions :: failed_posts))

let common_result_check ~max_rows ?(alternatives=[]) ~keys ~witnesses ~admissions ~post pre =
  let posts = if alternatives = [] then [post] else alternatives in
  check_common_result ~project:(project_sorted_posts ~max_rows ~pre ~admissions)
    ~realized:(sorted_point_possible ~max_rows) ~keys ~witnesses ~admissions ~posts pre

let common_result_possible ~keys ~witnesses ~admissions ~post pre =
  match check_common_result ~project:project_posts ~realized:(fun ~slack:_ _ -> true)
      ~keys ~witnesses ~admissions ~posts:[post] pre with
  | Covered -> false
  | Uncovered _ -> true

type quant_block =
  | Forall of Defs.VarSet.t
  | Exists of Defs.VarSet.t

(* A rational polyhedron with explicit strict inequalities [(a, b, loc)]
   standing for [a < b]. Keeping strict rows separate from [Leq] lets
   complementation flip [<] and [<=] across arbitrary quantifier alternations
   without reusing a slack variable across levels. *)
type linear_cell = {
  closed : formula;
  strict : (term * term * Defs.loc) list;
}

let empty_cell = { closed = []; strict = [] }

let is_tautology_region = function
  | [{ closed = []; strict = [] }] -> true
  | _ -> false

let fvs_cell { closed; strict } =
  List.fold_left (fun acc (a, b, _) ->
      VarSet.union acc (VarSet.union (fvs_term a) (fvs_term b)))
    (fvs_formula closed) strict

let fvs_region r =
  List.fold_left (fun acc c -> VarSet.union acc (fvs_cell c)) VarSet.empty r

let encode_cell d { closed; strict } =
  if strict = [] then closed else
  let gap = Lin (1, 1, d) in
  closed @ List.map (fun (a, b, lc) -> Leq (Add [a; gap], b, lc)) strict

(* After projecting with slack [d > 0] entering only as [+1 * d] in [Leq]
   rows, every projected [Leq] row keeps [coeff(d) >= 0] and no [Eq] or
   extremum mentions [d]. A positive [d] coefficient means strict [< 0]. *)
let decode_cell d phi =
  let zero = Cst (0, 1) in
  let rec aux closed strict = function
    | [] -> Some { closed = List.rev closed; strict = List.rev strict }
    | (Leq (_, _, _) as atom) :: rest ->
      (match flatten ~cmp_v:compare atom with
       | Leq_w (vs, c, lc) ->
         let slope = match List.assoc_opt (Coord.of_var d) vs with Some s -> s | None -> !/0 in
         assert (slope >=/ !/0);
         let vs = List.remove_assoc (Coord.of_var d) vs in
         if slope =/ !/0 then
           if vs = [] then
             if c >/ !/0 then None else aux closed strict rest
           else aux (atom :: closed) strict rest
         else if vs = [] then
           if c >=/ !/0 then None else aux closed strict rest
         else
           aux closed ((expand_w (vs, c, lc), zero, lc) :: strict) rest
       | _ -> assert false)
    | atom :: rest ->
      assert (not (VarSet.mem d (fvs_atom atom)));
      aux (atom :: closed) strict rest in
  aux [] [] phi

(* Standalone cell checks charge before creating the gap variable.
   Incremental checks charge each extension of an existing state here. *)
let extend_with_gap ~charge d ?state ?(require_linear=false) facts =
  if Option.is_some state then charge 1;
  match satisfiable_charged ~charge ?state facts with
  | Left _ -> None
  | Right next ->
    if require_linear && state_has_nonlinear next then raise Nonlinear_elimination;
    let nonpositive = [Leq (Lin (1, 1, d), Cst (0, 1), dummy_loc)] in
    if implies_cnj_charged ~charge next nonpositive then None else Some next

let cell_satisfiable_charged ~charge cell =
  charge 1;
  if cell.strict = [] then
    match satisfiable_charged ~charge cell.closed with
    | Left _ -> false
    | Right st ->
      if state_has_nonlinear st then raise Nonlinear_elimination else true
  else
    let d = Terms.fresh_num_var () in
    Option.is_some (extend_with_gap ~charge d ~require_linear:true (encode_cell d cell))

let cell_violations { closed; strict } =
  let closed_viols = concat_map (fun atom ->
      List.map (fun es -> [], es)
        (atom_violations (fun lc a b -> (b, a, lc)) atom)) closed in
  let strict_viols = List.map (fun (a, b, lc) -> [Leq (b, a, lc)], []) strict in
  closed_viols @ strict_viols

let region_project_exists_charged ~charge ~vars region =
  if VarSet.is_empty vars then region else
  let project_cell cell =
    charge 1;
    if VarSet.is_empty (VarSet.inter vars (fvs_cell cell)) then
      if cell_satisfiable_charged ~charge cell then [cell] else []
    else if cell.strict = [] then
      map_some (fun phi ->
          let c = { closed = phi; strict = [] } in
          if cell_satisfiable_charged ~charge c then Some c else None)
        (project_exists_charged ~charge ~vars cell.closed)
    else
      let d = Terms.fresh_num_var () in
      map_some (fun phi ->
          match decode_cell d phi with
          | None -> None
          | Some c ->
            if cell_satisfiable_charged ~charge c then Some c else None)
        (project_exists_charged ~charge ~vars (encode_cell d cell)) in
  unique_sorted (concat_map project_cell region)

let complement_region_charged ~charge ~context region =
  let from_ctx ctx =
    charge 1;
    let d = Terms.fresh_num_var () in
    let gap = Lin (1, 1, d) in
    let extend state facts = extend_with_gap ~charge d ~state facts in
    match extend empty_state (encode_cell d ctx) with
    | None -> []
    | Some st0 ->
      let rec go state acc_closed acc_strict = function
        | [] ->
          charge 1;
          [{ closed = acc_closed; strict = acc_strict }]
        | cell :: rest ->
          (match extend state (encode_cell d cell) with
           | None -> go state acc_closed acc_strict rest
           | Some _ ->
             concat_map (fun (ec, es) ->
                 let facts = ec @ List.map (fun (a, b, lc) -> Leq (Add [a; gap], b, lc)) es in
                 match extend state facts with
                 | None -> []
                 | Some next -> go next (ec @ acc_closed) (es @ acc_strict) rest)
               (cell_violations cell)) in
      go st0 ctx.closed ctx.strict region in
  unique_sorted (concat_map from_ctx context)

let region_project_forall_charged ~charge ~vars ~admission region =
  if is_tautology_region region then region
  else if admission = [] && VarSet.is_empty (VarSet.inter vars (fvs_region region)) then region
  else
    let bad = complement_region_charged ~charge
        ~context:[{ closed = admission; strict = [] }] region in
    let bad_outer = region_project_exists_charged ~charge ~vars bad in
    complement_region_charged ~charge ~context:[empty_cell] bad_outer

let dedup_atoms atoms =
  let is_refl = function Eq (t1, t2, _) -> t1 = t2 | _ -> false in
  let rec aux acc = function
    | [] -> List.rev acc
    | a :: rest ->
      if is_refl a || List.exists (eq_atom a) acc then aux acc rest
      else aux (a :: acc) rest in
  aux [] atoms

let dedup_strict strict =
  let rec aux acc = function
    | [] -> List.rev acc
    | (a, b, _ as s) :: rest ->
      if List.exists (fun (a', b', _) -> a = a' && b = b') acc then aux acc rest
      else aux (s :: acc) rest in
  aux [] strict

let region_intersect_charged ~charge ?(context=[]) r1 r2 =
  if r1 = [] || r2 = [] then [] else
  let d = Terms.fresh_num_var () in
  let base_st =
    if context = [] then Some empty_state
    else match satisfiable_charged ~charge context with
      | Left _ -> None | Right st -> Some st in
  match base_st with
  | None -> []
  | Some base_st ->
    let extend state facts = extend_with_gap ~charge d ~state facts in
    concat_map (fun c1 ->
        charge 1;
        match extend base_st (encode_cell d c1) with
        | None -> []
        | Some st1 ->
          map_some (fun c2 ->
              match extend st1 (encode_cell d c2) with
              | None -> None
              | Some _ ->
                Some { closed = dedup_atoms (c1.closed @ c2.closed);
                       strict = dedup_strict (c1.strict @ c2.strict) }) r2) r1
    |> unique_sorted

let quantified_clauses_valid ?(caller = "NumQuery.quantified_clauses_valid") ?max_rows ~prefix clauses =
  let all_forall, all_bound = List.fold_left (fun (fvs, all) block ->
      let vs = match block with Forall vs | Exists vs -> vs in
      if not (VarSet.is_empty (VarSet.inter all vs)) then
        invalid_arg (caller ^ ": overlapping quantifier blocks");
      let fvs = match block with Forall _ -> VarSet.union fvs vs | Exists _ -> fvs in
      fvs, VarSet.union all vs) (VarSet.empty, VarSet.empty) prefix in
  List.iter (fun (adm, post) ->
      if not (VarSet.subset (fvs_formula adm) all_forall) then
        invalid_arg (caller ^ ": admission variable not bound by Forall");
      if not (VarSet.subset (fvs_formula post) all_bound) then
        invalid_arg (caller ^ ": post variable not bound in prefix"))
    clauses;
  let charge = row_charge max_rows in
  let exception Refuted in
  let init_clause (adm, post) =
    charge 1;
    let adm = dedup_atoms adm in
    let post = dedup_atoms post in
    let adm_live = adm = [] ||
      (match satisfiable_charged ~charge adm with Right _ -> true | Left _ -> false) in
    if not adm_live then None
    else
      (* Satisfiable constant admission atoms are tautologies; drop them so
         every remaining atom belongs to a [Forall] block. *)
      let adm = List.filter (fun a -> not (VarSet.is_empty (fvs_atom a))) adm in
      let region =
        if post = [] then [empty_cell]
        else match satisfiable_charged ~charge post with
          | Left _ -> []
          | Right _ -> [{ closed = post; strict = [] }] in
      if is_tautology_region region then None
      else if adm = [] && region = [] then raise Refuted
      else Some (adm, region) in
  let same_adm a1 a2 = subformula a1 a2 && subformula a2 a1 in
  let group_by_adm comp =
    let rec insert (adm, region) = function
      | [] -> [adm, [region]]
      | (a, rs) :: rest when same_adm a adm -> (a, region :: rs) :: rest
      | item :: rest -> item :: insert (adm, region) rest in
    List.fold_left (fun acc item -> insert item acc) [] comp in
  let intersect_all ~context = function
    | [] -> assert false
    | first :: others ->
      List.fold_left (region_intersect_charged ~charge ~context) first others in
  let rec group_components = function
    | [] -> []
    | (ex0, c0) :: rest ->
      let rec grow exs comp pending =
        let joined, remaining = List.partition (fun (ex, _) ->
            not (VarSet.is_empty (VarSet.inter exs ex))) pending in
        if joined = [] then comp, remaining
        else
          let exs = List.fold_left (fun acc (ex, _) -> VarSet.union acc ex) exs joined in
          grow exs (List.rev_append (List.map snd joined) comp) remaining in
      let comp, remaining = grow ex0 [c0] rest in
      comp :: group_components remaining in
  let elim_block conjuncts = function
    | Forall vars ->
      map_some (fun (adm, region) ->
          let adm_here, adm_outer = List.partition (fun a ->
              not (VarSet.is_empty (VarSet.inter vars (fvs_atom a)))) adm in
          let region = region_project_forall_charged ~charge ~vars ~admission:adm_here region in
          if is_tautology_region region then None
          else if adm_outer = [] && region = [] then raise Refuted
          else Some (adm_outer, region))
        conjuncts
    | Exists vars ->
      let untouched, active = List.fold_left (fun (untouched, active) (adm, region) ->
          let ex = VarSet.inter vars (fvs_region region) in
          if VarSet.is_empty ex then (adm, region) :: untouched, active
          else untouched, (ex, (adm, region)) :: active) ([], []) conjuncts in
      let solved = map_some (function
          | [] -> None
          | [(adm, region)] ->
            let ex = VarSet.inter vars (fvs_region region) in
            let region = region_project_exists_charged ~charge ~vars:ex region in
            if is_tautology_region region then None
            else if adm = [] && region = [] then raise Refuted
            else Some (adm, region)
          | comp ->
            (* Merge conjuncts sharing the exact same admission before
               expanding any remaining per-conjunct admission atoms. *)
            let grouped = List.map (fun (adm, rs) ->
                adm, intersect_all ~context:adm rs) (group_by_adm comp) in
            match grouped with
            | [] -> None
            | [(adm, merged)] ->
              let ex = VarSet.inter vars (fvs_region merged) in
              let region = region_project_exists_charged ~charge ~vars:ex merged in
              if is_tautology_region region then None
              else if adm = [] && region = [] then raise Refuted
              else Some (adm, region)
            | (adm0, _) :: rest as grouped ->
              let adm_common = List.filter (fun a ->
                  List.for_all (fun (adm, _) -> List.exists (eq_atom a) adm) rest) adm0 in
              let materialized = List.map (fun (adm, region) ->
                  let adm_extra = List.filter (fun a ->
                      not (List.exists (eq_atom a) adm_common)) adm in
                  if adm_extra = [] then region
                  else
                    let neg_extra = complement_region_charged ~charge
                        ~context:[empty_cell] [{ closed = adm_extra; strict = [] }] in
                    unique_sorted (neg_extra @ region)) grouped in
              let merged = intersect_all ~context:adm_common materialized in
              let ex = VarSet.inter vars (fvs_region merged) in
              let region = region_project_exists_charged ~charge ~vars:ex merged in
              if is_tautology_region region then None
              else if adm_common = [] && region = [] then raise Refuted
              else Some (adm_common, region))
          (group_components active) in
      List.rev_append untouched solved in
  try
    let conjuncts = map_some init_clause clauses in
    let final = List.fold_left elim_block conjuncts (List.rev prefix) in
    List.for_all (fun (_, region) -> region <> []) final
  with Refuted -> false

(* Choose the value and all integer input coordinates in one solution.
   The equalities retain correlations between different input positions. *)
let witness_at_inputs ~max_rows ~integer value inputs phi loc =
  let charge = row_charge (Some max_rows) in
  let coordinate = Terms.fresh_var (if integer then Int_sort else Num_sort) in
  let indices = List.map (fun t -> t,Terms.fresh_var Int_sort) inputs in
  let facts = List.fold_right (fun (t,v) rest -> Eq (Lin (1,1,v),t,loc) :: rest)
      indices (Eq (Lin (1,1,coordinate),value,loc) :: phi) in
  let variables = VarSet.elements (fvs_formula facts) in
  let found = ref None in
  let sample eqs bounds =
    charge 1;
    if state_has_nonlinear (eqs, bounds, [], []) then false else
    let rec assign values = function
    | [] ->
      let at v = expand_cst (VarMap.find v values) in
      found := Some (at coordinate, List.map (fun (t,v) -> Eq (t,at v,loc)) indices);
      true
    | x::rest ->
      let lo,hi = coordinate_interval eqs bounds values x in
      let choose n =
        charge 1;
        assign (VarMap.add x n values) rest in
      if var_sort x <> Int_sort then choose (nearest_in_interval (lo,hi) (!/0)) else
      let lo,hi = Option.map ceiling_num lo,Option.map floor_num hi in
      match lo,hi with
      | Some l,Some h when l >/ h -> false
      | _ ->
        let nearest = nearest_in_interval (lo,hi) (!/0) in
        let rec retry offset =
          let above = nearest +/ offset and below = nearest -/ offset in
          let fits_above = Option.fold ~none:true ~some:(fun h -> above <=/ h) hi
          and fits_below = Option.fold ~none:true ~some:(fun l -> l <=/ below) lo in
          (fits_above && choose above) || (fits_below && choose below) ||
          ((fits_above || fits_below) && retry (offset +/ !/1)) in
        choose nearest || retry (!/1) in
    assign VarMap.empty variables in
  (try ignore (satisfiable_case_charged ~charge sample facts)
   with Terms.Contradiction _ -> ());
  !found

let constant_witness ~max_rows ~integer value phi loc =
  Option.map fst (witness_at_inputs ~max_rows ~integer value [] phi loc)

(* Sampling needs closed rows. Rounding is exact when a strict row relates
   integers. Any other row becomes stronger, which can only lose a sample. *)
let close_strict { closed; strict } =
  let close (a,b,loc) = match flatten ~cmp_v:compare (Leq (a,b,loc)) with
    | Leq_w w -> Leq (expand_w (round_integer_row ~strict:true w),Cst (0,1),loc)
    | _ -> assert false in
  closed @ List.map close strict

(* Samples, each an input and a payload, when there is a single way to violate
   the successor. Each further way adds one to the shared total. *)
let package_input_samples = 8

let refuted_package_bound ~max_rows ~inputs ~result ~admission ~post ~bands ~required ~successor loc =
  let complement = function
    | [a] -> (match int_complement a with Some b -> b | None -> raise Not_found)
    | _ -> raise Not_found in
  (* A query can run out of rows or overflow a coefficient. It then has no
     answer, but must not end the search: another sample can still refute. *)
  let attempt query =
    try Some (query ())
    with Projection_limit _ | Nonlinear_elimination | Terms.Contradiction _ -> None
       | Coefficient_overflow _ -> None in
  let project f = attempt (fun () ->
      List.map close_strict (f ~charge:(row_charge (Some max_rows)))) in
  try
    let live = List.map complement bands in
    let premise = live @ required @ admission @ post in
    if bands = [] || var_sort result <> Int_sort ||
       VarSet.mem result (fvs_formula admission) ||
       List.exists (fun t -> VarSet.mem result (fvs_term t) || is_nonlinear_term t) inputs ||
       List.exists is_nonlinear_atom (premise @ successor)
    then None else
    let input_vars = List.fold_left (fun vs t -> VarSet.union vs (fvs_term t)) VarSet.empty inputs in
    (* Each way to violate an atom is a region of its own, so [l=1] has the
       regions and the budget of [1<=l] and [l<=1]. Their order can differ,
       and with it the sample found. A strict row between integers has a
       closed form. One on a rational key stays strict: project the key out,
       and what remains relates the inputs and the payload. *)
    let violated bound (_,strict) =
      let integral,strict = List.partition_map (fun (a,b,lc as row) ->
          match int_complement (Leq (b,a,lc)) with
          | Some closed -> Left closed
          | None -> Right row) strict in
      let cell = { closed = integral @ premise; strict } in
      if strict = [] then Some (bound,[cell.closed]) else
      let vars = VarSet.filter (fun v ->
          var_sort v <> Int_sort && not (VarSet.mem v input_vars)) (fvs_cell cell) in
      project (fun ~charge -> region_project_exists_charged ~charge ~vars [cell])
      |> Option.map (fun cells -> bound,cells) in
    let regions = concat_map (fun bound ->
        List.filter_map (violated bound) (cell_violations { closed = [bound]; strict = [] }))
        successor in
    (* A region is a list of cells, and stands for their union. After a
       failed sample, cut the region into disjoint parts that leave the
       sample out, so no region meets a sample twice. The other payloads
       at its inputs come last, always without the tried one. When a key
       [excluded] it, limit them to the payloads that every key allows. No
       proof can exclude one of those, so a region meets this projection at
       most once. After a proof without an answer, the cut stands alone.
       Each coordinate takes an integer value, so [a < b] is [a + 1 <= b]. *)
    let less a b = Leq (add a (Cst (1,1)),b,loc) in
    let opened_result = Lin (1,1,result) in
    let other_payloads ~excluded admission payload =
      let allowed = if not excluded then None else
          let vars = VarSet.remove result
              (VarSet.union (fvs_formula admission) (fvs_formula post)) in
          project (fun ~charge -> region_project_forall_charged ~charge ~vars ~admission
                      [{ closed = post; strict = [] }]) in
      let cells = Option.value ~default:[[]] allowed in
      List.map (fun cut -> List.map (List.cons cut) cells)
        [less opened_result payload; less payload opened_result] in
    let rec outside payloads = function
      | Eq (t,at,_) as here :: rest ->
        [[less t at]] :: [[less at t]] ::
        List.map (List.map (fun cell -> here :: cell)) (outside payloads rest)
      | _ -> payloads in
    (* One allowance for the whole call bounds the cells built between
       samples. Charge before building them. *)
    let charge = row_charge (Some max_rows) in
    let meet region part =
      charge (List.length region * List.length part);
      concat_map (fun cell -> List.map (fun limits -> limits @ cell) part) region in
    (* Breadth first, so every violation has its first sample before any
       has a second, and other inputs are queued before other payloads. Only
       a sample counts against [left]. The search is a shortcut bounded by
       that budget, and it is not complete. A proof without an answer still
       spends its sample. A violation whose projection has no answer, or a
       cell whose witness search has none, is dropped and not retried. The
       call ends when the allowance for cells does. A step that needs more
       goes to inference, which is accepted. *)
    let rec search left = function
      | (_,[]) :: rest -> search left rest
      | (bound,(cell :: cells as region)) :: rest when left > 0 ->
        (match Option.join (attempt (fun () ->
             witness_at_inputs ~max_rows ~integer:true opened_result inputs cell loc)) with
         | None -> search left ((bound,cells) :: rest)
         | Some (payload,fixed) ->
           (* Keep the input and payload. The recursive call can choose
              any key admitted at that input, even if the sample did not. *)
           let admission = fixed @ admission in
           let sb = VarMap.singleton result (payload,loc) in
           let refuted () =
             let opened = subst_num_formula sb post in
             let vars = VarSet.union (fvs_formula admission) (fvs_formula opened) in
             if quantified_clauses_valid ~max_rows ~prefix:[Forall vars] [admission,opened]
             then Some (fixed, payload, subst_atom (fun _ _ t -> t) sb bound)
             else None in
           match attempt refuted with
           | Some (Some _ as found) -> found
           | answer -> search (left - 1)
               (rest @ List.map (fun part -> bound,meet region part)
                   (outside (other_payloads ~excluded:(answer <> None) admission payload) fixed)))
      | _ -> None in
    search (package_input_samples + List.length regions - 1) regions
  with Not_found | Projection_limit _ | Coefficient_overflow _ -> None

let bounded_integer_points ~max_rows ~max_points value formulas loc =
  let charge = row_charge (Some max_rows) in
  let coordinate = Terms.fresh_num_var () in
  let link = Eq (Lin (1,1,coordinate),value,loc) in
  let points = ref [] in
  let rec add hi n =
    if n <=/ hi then (
      if not (List.exists ((=/) n) !points) then (
        if List.length !points >= max_points then raise (Projection_limit Enumeration);
        points := n :: !points);
      add hi (n +/ !/1)) in
  let collect eqs bounds =
    charge 1;
    if state_has_nonlinear (eqs, bounds, [], []) then raise Nonlinear_elimination;
    (match coordinate_interval eqs bounds VarMap.empty coordinate with
     | Some lo,Some hi -> add (floor_num hi) (ceiling_num lo)
     | _ -> raise (Projection_limit Unbounded));
    (* Keep visiting the linear cases to cover every interval. *)
    false in
  List.iter (fun phi ->
      let facts = link :: phi in
      let hidden = VarSet.remove coordinate (fvs_formula facts) in
      List.iter (fun cell ->
          try ignore (satisfiable_case_charged ~charge collect cell)
          with Terms.Contradiction _ -> ())
        (project_exists_charged ~charge ~vars:hidden facts)) formulas;
  List.map expand_cst !points

(* Eliminate numeric variables outside [protected] that are defined by linear
   equations in a branch premise, returning the constraints that still
   restrict [protected]. *)
let residual_premise_guards ~protected phi =
  let cmp_v = state_cmp_v in
  let rec eliminate acc = function
    | [] -> List.rev acc
    | Eq_w (vars, _, _ as w) :: rest ->
      (match List.find_opt (function
           | V [v], _ ->
             not (VarSet.mem v protected) &&
             not (List.exists (fun (m, _) -> Coord.degree m >= 2 && Coord.has_var v m) vars)
           | _ -> false) vars with
       | Some (V [v], _) ->
         let _, rhs = extract_v_subst (Coord.of_var v) w in
         let sb = MonMap.singleton (Coord.of_var v) (norm_w ~cmp_v rhs) in
         let subst = subst_w_formula ~cmp_v sb in
         eliminate [] (subst (List.rev_append acc rest))
       | _ -> eliminate (Eq_w w :: acc) rest)
    | atom :: rest -> eliminate (atom :: acc) rest in
  try expand_formula (eliminate [] (flatten_formula ~cmp_v phi))
  with Coefficient_overflow _ -> phi

(* A nonempty invariant satisfying [guard] and [step] must admit a step in the
   recession cone of [guard], i.e. [A (v' - v) + B (z' - z) <= 0] for fresh
   copies [z'] of non-parameter variables. When [guard @ step] is satisfiable
   but adding those homogeneous differences is not, Farkas's lemma exhibits a
   linear ranking functional bounded below on [guard] that decreases strictly
   on every step, refuting any nonempty invariant. *)
let try_direct_witness cnj =
  let eval env =
    let rec go = function
      | Cst (i, j) -> Num.div_num (Num.num_of_int i) (Num.num_of_int j)
      | Lin (i, j, v) ->
        Num.mult_num (Num.div_num (Num.num_of_int i) (Num.num_of_int j)) (env v)
      | Add ts ->
        List.fold_left (fun acc t -> Num.add_num acc (go t)) (Num.Int 0) ts
      | Mul ts ->
        List.fold_left (fun acc t -> Num.mult_num acc (go t)) (Num.Int 1) ts in
    go in
  let atom_holds env = function
    | Eq (a, b, _) -> Num.eq_num (eval env a) (eval env b)
    | Leq (a, b, _) -> Num.le_num (eval env a) (eval env b)
    | Opti _ | Subopti _ -> false in
  let guided =
    let vals = Hashtbl.create 8 in
    let record v c is_lower =
      let c =
        if var_sort v = Int_sort then
          if is_lower then Num.ceiling_num c else Num.floor_num c
        else c in
      match Hashtbl.find_opt vals v with
      | None -> Hashtbl.replace vals v c
      | Some cur ->
        if (is_lower && Num.gt_num c cur) || (not is_lower && Num.lt_num c cur) then
          Hashtbl.replace vals v c in
    List.iter (function
        | Leq (Cst (i, j), Lin (a, b, v), _) when a > 0 && b > 0 ->
          let c = Num.div_num (Num.div_num (Num.num_of_int i) (Num.num_of_int j))
              (Num.div_num (Num.num_of_int a) (Num.num_of_int b)) in
          record v c true
        | Leq (Lin (a, b, v), Cst (i, j), _) when a > 0 && b > 0 ->
          let c = Num.div_num (Num.div_num (Num.num_of_int i) (Num.num_of_int j))
              (Num.div_num (Num.num_of_int a) (Num.num_of_int b)) in
          record v c false
        | Eq (Lin (a, b, v), Cst (i, j), _)
        | Eq (Cst (i, j), Lin (a, b, v), _) when a <> 0 && b <> 0 ->
          let c = Num.div_num (Num.div_num (Num.num_of_int i) (Num.num_of_int j))
              (Num.div_num (Num.num_of_int a) (Num.num_of_int b)) in
          if var_sort v <> Int_sort || Num.is_integer_num c then
            Hashtbl.replace vals v c
        | _ -> ())
      cnj;
    fun v -> Option.value (Hashtbl.find_opt vals v) ~default:(Num.Int 0) in
  let candidates = [
    guided;
    (fun _ -> Num.Int 0);
    (fun _ -> Num.Int 1);
    (fun _ -> Num.Int (-1));
  ] in
  if List.exists (fun env -> List.for_all (atom_holds env) cnj) candidates then true
  else
    (* A single nonlinear real equality over a convex linear region is inhabited
       by the Intermediate Value Theorem whenever two sample points satisfy all
       remaining linear atoms with opposite signs of [a - b] (e.g. [x*x = 2],
       while [x*x = -1] has no sign change and stays inconclusive). *)
    let nonlin, lin = List.partition NumDefs.is_nonlinear_atom cnj in
    match nonlin with
    | [Eq (a, b, _)]
      when List.for_all (function Eq _ | Leq _ -> true | Opti _ | Subopti _ -> false) lin
        && VarSet.for_all (fun v -> var_sort v = Num_sort) (fvs_formula cnj) ->
      let ivt_pts = [
        guided;
        (fun _ -> Num.Int 0);
        (fun _ -> Num.Int 1);
        (fun _ -> Num.Int (-1));
        (fun _ -> Num.Int 2);
        (fun _ -> Num.Int (-2));
      ] in
      let lin_ok = List.filter (fun env -> List.for_all (atom_holds env) lin) ivt_pts in
      let signs =
        List.map (fun env -> Num.sign_num (Num.sub_num (eval env a) (eval env b))) lin_ok in
      List.exists (fun s -> s < 0) signs && List.exists (fun s -> s > 0) signs
    | _ -> false

type inhabitation_verdict =
  | Inhabited
  | Uninhabited of exn
  | Inconclusive

let check_num_inhabited ~max_rows loc cnj =
  let verdict =
    if cnj = [] || try_direct_witness cnj then Inhabited
    else
      let has_int =
        VarSet.exists (fun v -> var_sort v = Int_sort) (fvs_formula cnj) in
      let charge = NumLogic.row_charge (Some max_rows) in
      match NumLogic.satisfiable ~max_rows cnj with
      | Left (Terms.Contradiction _ as exn) -> Uninhabited exn
      | Left _ -> Inconclusive
      | Right state ->
        if NumLogic.state_has_nonlinear state then Inconclusive
        else if not has_int then Inhabited
        else if not (NumLogic.satisfiable_sorted_charged ~charge ~on_limit:true cnj) then
          Uninhabited
            (Terms.Contradiction (Num_sort, "Unsatisfiable integer precondition", None, loc))
        else if not (NumLogic.satisfiable_sorted_charged ~charge ~on_limit:false cnj) then
          Inconclusive
        else Inhabited in
  match verdict with
  | Inhabited -> ()
  | Uninhabited exn -> raise exn
  | Inconclusive ->
    raise (Terms.NoAnswer (Num_sort,
                           "Could not witness satisfiability of numeric precondition",
                           None, loc))

(* A rational projection preserves existence over integers when each
   remaining integer witness ranges over an interval with integral endpoints.
   Bounds on different hidden integers must be independent. *)
let integral_intervals ~charge hidden phi =
  let integers = int_coordinates hidden in
  VarSet.is_empty integers ||
  List.for_all (fun a ->
      match VarSet.elements (VarSet.inter integers (fvs_atom a)) with
      | [] -> true
      | [v] ->
        (match flatten ~charge ~cmp_v:compare a with
         | Leq_w ((ms, _, _) as w) when List.mem_assoc (Coord.of_var v) ms && not (w_has_nonlinear w) ->
           integer_w (snd (extract_v_subst (Coord.of_var v) w))
         | _ -> false)
      | _ -> false) phi

let entails_exists ~charge ~hidden premise goal =
  let st = satisfiable_case_charged ~charge (fun _ _ -> true) premise in
  let implies = implies_cnj_charged ~charge st in
  if VarSet.is_empty hidden then implies goal
  else
    let keep = VarSet.diff (fvs_formula (premise @ goal)) hidden in
    match separate_subst_charged ~charge empty_q ~keep ~apply:true (premise @ goal) with
    | exception Terms.Contradiction _ -> false
    | _, _, rest ->
      let remaining = VarSet.inter hidden (fvs_formula rest) in
      if VarSet.is_empty remaining then implies rest
      else integral_intervals ~charge remaining rest &&
        match project_exists_charged ~charge ~vars:remaining rest with
        | [] -> false
        | [cell] -> implies cell
        | cells ->
          Terms.preserving_fresh_ids @@ fun () ->
          let region closed = {closed; strict = []} in
          complement_region_charged ~charge ~context:[region premise]
            (List.map region cells) = []

let implies_projected ~max_rows ~keep_vars premise goal =
  if goal = [] then true else
  let keep = VarSet.union keep_vars (fvs_formula premise) in
  let hidden = VarSet.diff (fvs_formula goal) keep in
  try entails_exists ~charge:(row_charge (Some max_rows)) ~hidden premise goal with
  | Projection_limit _ | Nonlinear_elimination -> false
  | Coefficient_overflow _ -> false

let specializes_rigid ~max_rows q ~is_rigid ~can_elim premise body =
  let rigid = VarSet.filter is_rigid (fvs_formula (premise @ body)) in
  if VarSet.is_empty rigid || body = [] then false
  else
    let charge = row_charge (Some max_rows) in
    let linked atoms r =
      let _, connected = Terms.connected [r] ([], atoms) in
      Terms.fvs_formula connected in
    (* Solving [k = 1] in the premise [k = n] would silently specialize
       [n]. Keep later aliases of a rigid index fixed. *)
    let atoms = formula_of_sort premise in
    let protected =
      VarSet.fold (fun r acc ->
          let locals = VarSet.filter (fun v -> q.cmp_v v r = Right_of) (linked atoms r) in
          VarSet.union locals acc)
        rigid rigid in
    let sb, _, _ = separate_subst_charged ~charge q ~keep:protected ~apply:false body in
    let sb = VarMap.filter (fun v (t, _) ->
        VarSet.for_all (fun r -> not (VarSet.mem r protected) || can_elim r v)
          (Terms.fvs_typ t)) sb in
    (* Supply the inputs of one opening together, in prefix order. Each
       result becomes available to the next call. Projecting all later
       witnesses together would couple successive integer lengths and
       pull in unrelated openings. *)
    let independent, dependent = VarMap.partition (fun _ (t, _) ->
        VarSet.is_empty (VarSet.inter protected (Terms.fvs_typ t))) sb in
    let original = subst_formula independent premise in
    let atoms = formula_of_sort original in
    let cmp = make_cmp q in
    let inputs =
      VarSet.elements (fvs_formula original)
      |> List.filter (fun v -> VarMap.mem v dependent)
      |> List.sort (fun v w -> cmp w v) in
    let rec narrows current = function
      | [] -> false
      | v :: rest ->
        let _, part = Terms.connected [v] ([], atoms) in
        let component = Terms.fvs_formula part in
        let inside w = VarSet.mem w component in
        let bindings = VarMap.filter (fun w _ -> inside w) dependent in
        let updated = subst_formula bindings current in
        let goal = subst_formula bindings (sort_formula part) in
        let sources = VarMap.fold (fun _ (t, _) acc -> VarSet.union acc (Terms.fvs_typ t))
            bindings VarSet.empty in
        VarSet.exists (fun r ->
            let later = VarSet.filter (fun w -> inside w && q.cmp_v w r = Right_of) rigid in
            let prior = List.filter (fun a ->
                VarSet.is_empty (VarSet.inter later (fvs_atom a))) current in
            not (entails_exists ~charge ~hidden:later prior goal))
          (VarSet.inter protected sources)
        || narrows updated (List.filter (fun w -> not (inside w)) rest) in
    narrows original inputs ||
    let premise = subst_formula sb premise and body = subst_formula sb body in
    let atoms = formula_of_sort body in
    let relevant = VarSet.fold (fun r acc -> VarSet.union acc (linked atoms r))
        protected protected in
    let required, visible = List.partition (fun a ->
        not (VarSet.is_empty (VarSet.inter relevant (fvs_atom a)))) body in
    let premise = visible @ premise in
    let hidden =
      VarSet.filter (fun v ->
          not (VarSet.mem v protected) &&
          VarSet.for_all (fun r -> can_elim r v) (VarSet.inter protected (linked atoms v)))
        (VarSet.diff (fvs_formula required) (fvs_formula premise)) in
    not (entails_exists ~charge ~hidden premise required)

let refutes_recursive_step ?max_rows ~params ~guard step =
  Terms.preserving_fresh_ids @@ fun () ->
  let guard = List.filter (fun a ->
      is_linear_atom a && not (NumDefs.is_nonlinear_atom a)) guard in
  if guard = [] || params = [] then None else
  let step = linear_atoms step in
  let base = guard @ step in
  try
    match satisfiable ?max_rows base with
    | Left _ -> None
    | Right state ->
      let param_map = varmap_of_assoc params in
      let ren = VarSet.fold (fun v acc ->
          let target =
            try VarMap.find v param_map
            with Not_found -> Terms.fresh_num_var () in
          VarMap.add v target acc) (fvs_formula guard) VarMap.empty in
      let recession = List.map (function
          | Eq (t1, t2, lc) ->
            Eq (Add [hvsubst_term ren t1; t2], Add [t1; hvsubst_term ren t2], lc)
          | Leq (t1, t2, lc) ->
            Leq (Add [hvsubst_term ren t1; t2], Add [t1; hvsubst_term ren t2], lc)
          | Opti _ | Subopti _ -> assert false) guard in
      match satisfiable ?max_rows ~state recession with
      | Left (Terms.Contradiction (_, _, _, lc)) -> Some lc
      | Left _ -> Some dummy_loc
      | Right _ -> None
  with Projection_limit _ | Nonlinear_elimination -> None
     | Coefficient_overflow _ -> None
