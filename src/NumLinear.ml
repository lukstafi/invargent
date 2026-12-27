(** Stateless linear polytope and opening helpers over {!NumLogic} (#349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2013–2026
*)

open Defs
open NumDefs
open Num
open Aux
open NumLogic

(* Linear-only helpers for cyclic-value routines ([Cycles]). Any row with a
   degree >= 2 monomial raises [Not_found], so linear point/polyhedron checks
   never accept spurious monomial-relaxed solutions. *)
module CycleLinear = struct
  type lin_w = (var_name * num) list * num * loc
  type w = lin_w
  type w_subst = w VarMap.t
  type w_atom =
    | Eq_w of w | Leq_w of w | Opti_w of (w * w) | Subopti_w of (w * w)

  let lin_of_w (mons, c, lc) : lin_w =
    List.map (function V [v], k -> v, k | _ -> raise Not_found) mons, c, lc

  let w_of_lin (vs, c, lc) : (mon * num) list * num * loc =
    List.map (fun (v, k) -> Coord.of_var v, k) vs, c, lc

  let compare_comb vars1 vars2 =
    let rec loop = function
      | [], [] -> 0
      | [], _ -> -1
      | _, [] -> 1
      | (v1, k1)::vars1, (v2, k2)::vars2 ->
        let c = compare v1 v2 in
        if c <> 0 then c
        else
          let c = compare_num k1 k2 in
          if c <> 0 then c
          else loop (vars1, vars2) in
    loop (vars1, vars2)

  module CombMap = Map.Make (struct
      type t = (var_name * num) list
      let compare = compare_comb
    end)

  let state_cmp_v = state_cmp_v
  let zero_p (vs, c, _) = vs = [] && c =/ !/0
  let fvs_w (vs, _, _) = vars_of_list (List.map fst vs)
  let mult c (vs, cst, lc) = List.map (fun (v, k) -> v, c */ k) vs, c */ cst, lc
  let norm_w ~cmp_v w = lin_of_w (norm_w ~cmp_v (w_of_lin w))
  let sum_w ~cmp_v w1 w2 = lin_of_w (sum_w ~cmp_v (w_of_lin w1) (w_of_lin w2))
  let diff ~cmp_v w1 w2 = lin_of_w (diff ~cmp_v (w_of_lin w1) (w_of_lin w2))
  let equal_w ~cmp_v w1 w2 = zero_p (diff ~cmp_v w1 w2)
  let compare_w ~cmp_v w1 w2 =
    match diff ~cmp_v w1 w2 with
    | [], cst, _ -> Num.compare_num cst !/0
    | (_, k)::_, _, _ -> Num.compare_num k !/0
  let subst_w ~cmp_v sb w =
    let sb = VarMap.fold (fun v rhs acc -> MonMap.add (Coord.of_var v) (w_of_lin rhs) acc) sb MonMap.empty in
    lin_of_w (subst_w ~cmp_v sb (w_of_lin w))
  let flatten ~cmp_v a =
    match flatten ~cmp_v a with
    | Eq_w w -> Eq_w (lin_of_w w)
    | Leq_w w -> Leq_w (lin_of_w w)
    | Opti_w (w1, w2) -> Opti_w (lin_of_w w1, lin_of_w w2)
    | Subopti_w (w1, w2) -> Subopti_w (lin_of_w w1, lin_of_w w2)
  let split_flatten ~cmp_v phi =
    let eq, leq, opt, subopt = split_flatten ~cmp_v phi in
    List.map lin_of_w eq, List.map lin_of_w leq,
    List.map (fun (a, b) -> lin_of_w a, lin_of_w b) opt,
    List.map (fun (a, b) -> lin_of_w a, lin_of_w b) subopt
  let expand_cst = expand_cst
  let expand_w w = expand_w (w_of_lin w)
  let expand_atom equ w = expand_atom equ (w_of_lin w)
  let taut_ineq (vs, c, _) = vs = [] && c <=/ !/0
  let integer_w (vars, cst, _) =
    Num.is_integer_num cst &&
    List.for_all (fun (v, c) -> var_sort v = Int_sort && Num.is_integer_num c) vars
  let subsort_w v w =
    var_sort v <> Int_sort || integer_w w
end

let cycle_rows phi =
  let open CycleLinear in
  let eq,leq,opt,subopt = split_flatten ~cmp_v:state_cmp_v phi in
  if opt<>[] || subopt<>[] then raise Not_found;
  eq @ List.map (mult !/(-1)) eq @ leq

let eval_w point (vs,c,_) = List.fold_left (fun r (v,k) ->
    try r +/ k */ VarMap.find v point with Not_found -> r) c vs

(* Incremental feasibility for linear half-spaces in a small public space.
   If the current feasible point violates a new closed half-space, their
   intersection is feasible exactly when its boundary contains a feasible
   point. Substitution on that boundary removes a coordinate. *)
let cycle_point ?pivot rows =
  let open CycleLinear in
  let rec solve rows =
    let rec add point kept = function
      | [] -> Some point
      | row::rest when eval_w point row <=/ !/0 -> add point (row::kept) rest
      | ([],_,_)::_ -> None
      | (((v,k)::vs,c,lc) as row)::rest ->
        Option.iter (fun charge -> charge (max 1 (List.length kept))) pivot;
        let boundary = mult (!/(-1) // k) (vs,c,lc) in
        let replace = subst_w ~cmp_v:state_cmp_v (VarMap.singleton v boundary) in
        match solve (List.rev_map replace kept) with
        | None -> None
        | Some p -> add (VarMap.add v (eval_w p boundary) p) (row::kept) rest in
    add VarMap.empty [] rows in
  solve rows

(* Normalize a row by the magnitude of its leading coefficient so positive
   scalar multiples share a direction while keeping their sign. *)
let normalize_cycle_row ((vs,c,_) as w) =
  let lead = match vs with (_,k)::_ -> k | [] -> c in
  if lead =/ !/0 then w else CycleLinear.mult (!/1 // abs_num lead) w

(* Same normalized linear part with a smaller or equal constant is implied
   without calling the LP solver. *)
let row_dominated (vs1,c1,_) (vs2,c2,_) =
  c1 <=/ c2 && List.length vs1 = List.length vs2 &&
  List.for_all2 (fun (v1,k1) (v2,k2) -> v1 = v2 && k1 =/ k2) vs1 vs2

(* [dominated_by parent row] tells whether one row of [parent] implies [row]. *)
let dominated_by parent =
  let parent = List.map normalize_cycle_row parent in
  fun row -> List.exists (row_dominated (normalize_cycle_row row)) parent

(* A nonempty polyhedron entails a row iff its homogenized cone has no
   point with violation at least one. A recession violation can be added to
   any feasible base point. Keep all intermediate coefficients rational.
   Returns [None] on entailment or [Some (q, scale)] violating [row]. *)
let cone_counterexample ?pivot ~avoid parent loc =
  let open CycleLinear in
  let cmp_v = state_cmp_v in
  let parent_vars =
    List.fold_left (fun acc w -> VarSet.union acc (fvs_w w)) avoid parent in
  let fresh_scale used =
    let rec next () =
      let v = Terms.fresh_num_var () in
      if VarSet.mem v used then next () else v in
    next () in
  let build_cone scale =
    let lift (vs,c,lc) = norm_w ~cmp_v ((scale,c)::vs,!/0,lc) in
    lift, ([scale,!/(-1)],!/0,loc)::List.map lift parent in
  let scale = fresh_scale parent_vars in
  let lift, cone = build_cone scale in
  fun row ->
    let scale, lift, cone =
      if VarSet.mem scale (fvs_w row) then
        let scale' = fresh_scale (VarSet.union parent_vars (fvs_w row)) in
        let lift', cone' = build_cone scale' in
        scale', lift', cone'
      else scale, lift, cone in
    let vs,_,lc = mult !/(-1) (lift row) in
    match cycle_point ?pivot ((vs,!/1,lc)::cone) with
    | None -> None
    | Some q ->
      let s = try VarMap.find scale q with Not_found -> !/0 in
      Some (VarMap.remove scale q, s)

let cycle_entails_counterexample ?lp_count ?pivot parent loc =
  let counterexample =
    cone_counterexample ?pivot ~avoid:VarSet.empty parent loc in
  let dominated = dominated_by parent in
  fun ((vars,c,_) as row) ->
    if vars=[] then (if c <=/ !/0 then None else Some (VarMap.empty, !/1))
    else if dominated row then None
    else (
      Option.iter incr lp_count;
      counterexample row)

let cycle_entails ?pivot parent loc =
  let ce = cycle_entails_counterexample ?pivot parent loc in
  fun row -> ce row = None

(* Turn a homogenized violation [(q, s)] of [row] into a feasible point of
   [parent] where [row > 0], shifting [pt] along a recession ray when [s = 0]. *)
let witness_point pt (q, s) row =
  if s >/ !/0 then VarMap.map (fun x -> x // s) q
  else
    let v0 = eval_w pt row in
    let t = max_num !/1 (!/1 -/ v0) in
    VarMap.merge (fun _ a b -> match a, b with
        | Some x, Some y -> Some (x +/ t */ y)
        | Some x, None -> Some x
        | None, Some y -> Some (t */ y)
        | None, None -> None) pt q

(* Isolate an index in an affine row. For a negative coefficient an
   inequality gives a lower bound on this index. *)
let cycle_bound v (vs,c,lc) =
  let k = List.assoc v vs in
  k,CycleLinear.mult (!/(-1) // k) (List.remove_assoc v vs,c,lc)

(* Two lower bounds can compute |u| at a fresh witness. Keep the original
   rows as evidence, including their orientation, regardless of row order. *)
let cycle_abs v allowed rows =
  let open CycleLinear in
  let bounds = map_some (fun row -> try
      let k,rhs = cycle_bound v row in
      if k </ !/0 && VarSet.subset (fvs_w rhs) allowed then Some (rhs,row) else None
    with Not_found -> None) rows in
  let rec pair = function
    | [] -> raise Not_found
    | (u,r)::rest ->
      let opposite = mult !/(-1) u in
      try let _,s = List.find (fun (w,_) -> equal_w ~cmp_v:state_cmp_v w opposite) bounds in
          u,[r;s]
      with Not_found -> pair rest in
  pair bounds

(* Build an acyclic, sort-valid equality substitution from the equalities
   present in [parent] (opposing inequality pairs [w <= 0] and [-w <= 0],
   which [cycle_rows] emits for every [Eq] atom). Used to reduce candidate
   witnesses like [n/2] to [m] when the premise asserts [n = 2 m]. *)
let premise_eq_subst hidden parent =
  let open CycleLinear in
  let cmp_v = state_cmp_v in
  let eqs = List.filter (fun w ->
      List.exists (equal_w ~cmp_v (mult !/(-1) w)) parent) parent in
  let rec solve sb = function
    | [] -> sb
    | row :: rest ->
      let (vs, _, _) as row = subst_w ~cmp_v sb row in
      let candidates = List.filter_map (fun (v, k) ->
          if VarSet.mem v hidden || k =/ !/0 then None else
          let rhs = snd (cycle_bound v row) in
          if subsort_w v rhs then Some (v, k, rhs) else None) vs in
      let pick = match List.find_opt (fun (_, k, _) -> abs_num k =/ !/1) candidates with
        | Some hit -> Some hit
        | None -> (match candidates with hit :: _ -> Some hit | [] -> None) in
      match pick with
      | None -> solve sb rest
      | Some (v, _, rhs) ->
        let step = VarMap.singleton v rhs in
        let sb = VarMap.add v rhs (VarMap.map (subst_w ~cmp_v step) sb) in
        solve sb rest in
  solve VarMap.empty eqs

let normalize_int_witness ~cmp_v prem_sb v w =
  let open CycleLinear in
  if subsort_w v w then Some w
  else
    let w' = subst_w ~cmp_v prem_sb w in
    if subsort_w v w' then Some w' else None

(* A written lift can give straight-line definitions for its private
   indices. Choose a tight absolute value when the caller settles its sign.
   The remaining rows are verified on the full caller after substitution. *)
let cycle_opening parent hidden eq leq loc =
  let open CycleLinear in
  let cmp_v = state_cmp_v and entails = cycle_entails parent loc in
  let prem_sb = premise_eq_subst hidden parent in
  let normalize = normalize_int_witness ~cmp_v prem_sb in
  let known = VarSet.diff (List.fold_left (fun vs w -> VarSet.union vs (fvs_w w))
      VarSet.empty (eq @ leq)) hidden in
  let rec open_rows pending eq leq =
    if VarSet.is_empty pending then
      List.for_all entails (eq @ List.map (mult !/(-1)) eq @ leq)
    else
      let from_eq = map_some (fun row -> match VarSet.elements (VarSet.inter pending (fvs_w row)) with
          | [v] ->
            Option.map (fun w -> v, w) (normalize v (snd (cycle_bound v row)))
          | _ -> None) eq in
      let choices = if from_eq<>[] then from_eq else
          map_some (fun v -> try
              let u,_ = cycle_abs v known leq in
              match normalize v u with
              | None -> None
              | Some u ->
                let neg = mult !/(-1) u in
                if entails neg then Some (v,u) else if entails u then Some (v,neg) else None
            with Not_found -> None) (VarSet.elements pending) in
      if choices=[] then false else
      let sb = varmap_of_assoc choices in
      let replace = subst_w ~cmp_v sb in
      open_rows (VarSet.diff pending (varmap_domain sb)) (List.map replace eq) (List.map replace leq) in
  open_rows (VarSet.inter hidden (List.fold_left (fun vs w -> VarSet.union vs (fvs_w w))
      VarSet.empty (eq @ leq))) eq leq

let cycle_coefficient v vs = try List.assoc v vs with Not_found -> !/0

(* The projection of a conjunctive lift is convex. On each line through a
   caller cell it suffices to open the finite endpoints and lift its unbounded
   directions into the recession cone. Recurse on endpoint hyperplanes. This
   checks whole caller families even when a tight witness changes sign. *)
let cycle_fibres ~budget parent hidden eq leq loc =
  let open CycleLinear in
  let cmp_v = state_cmp_v and budget = ref budget in
  let vars rows = List.fold_left (fun vs w -> VarSet.union vs (fvs_w w)) VarSet.empty rows in
  let feasible = function [] -> true | rows -> cycle_point rows<>None in
  let rec cover parent eq leq =
    if !budget<=0 then false else (
      decr budget;
      not (feasible parent) || cycle_opening parent hidden eq leq loc ||
      if VarSet.exists (fun v -> var_sort v = Int_sort) hidden then false else
      let public = VarSet.diff (vars (parent @ eq @ leq)) hidden in
      if VarSet.is_empty public then false else
      let pivot v =
        let lower,upper = List.fold_left (fun (lo,hi) row -> try
            let k,w = cycle_bound v row in if k </ !/0 then w::lo,hi else lo,w::hi
          with Not_found -> lo,hi) ([],[]) parent in
        let unique = unique_sorted ~cmp:(compare_w ~cmp_v) in
        let lower = unique lower and upper = unique upper in
        try let fixed = List.find (fun l -> List.exists (equal_w ~cmp_v l) upper) lower in
            1,v,[fixed],[]
        with Not_found ->
          let ends = unique (lower @ upper) in
          let ends = if ends=[] then [[],!/0,loc] else ends in
          let rays = (if lower=[] then [!/(-1)] else []) @ (if upper=[] then [!/1] else []) in
          List.length ends+List.length rays,v,ends,rays in
      let _,v,ends,rays = List.hd (List.sort (fun (a,_,_,_) (b,_,_,_) -> compare a b)
          (List.map pivot (VarSet.elements public))) in
      List.for_all (fun sign ->
          let at_infinity (vs,_,lc) = List.filter (fun (p,_) -> VarSet.mem p hidden) vs,
            sign */ cycle_coefficient v vs,lc in
          cycle_opening [] hidden (List.map at_infinity eq) (List.map at_infinity leq) loc) rays &&
      List.for_all (fun w ->
          let replace = subst_w ~cmp_v (VarMap.singleton v w) in
          cover (List.filter (fun row -> not (taut_ineq row)) (List.map replace parent))
            (List.map replace eq) (List.map replace leq)) ends) in
  cover parent eq leq

(* A definition of a hidden index: a linear term, or the absolute value of
   one. Each term mentions only known indices and earlier definitions. *)
type opening_def = Opening_eq of term | Opening_abs of term

let expand_opening_defs defs =
  List.map (function
      | v, `Eq w -> v, Opening_eq (CycleLinear.expand_w w)
      | v, `Abs u -> v, Opening_abs (CycleLinear.expand_w u)) defs

(* Fourier-Motzkin projection, choosing the pivot with the fewest output
   rows and merging parallel half-spaces at every stage. *)
let project_cycle_rows ?pivot ?limit ?(reduce=false) vars initial loc =
  let open CycleLinear in
  let cmp_v = state_cmp_v in
  let limit = Option.value limit ~default:(List.length initial * List.length initial) in
  let constraints rows =
    let faces = List.fold_left (fun faces (vs,c,_) -> match vs with
        | [] -> if c >/ !/0 then raise Not_found else faces
        | (_,lead)::_ ->
          let scale = abs_num lead in
          let dir = List.map (fun (v,k) -> v,k // scale) vs and c = c // scale in
          let c = try max_num c (CombMap.find dir faces) with Not_found -> c in
          CombMap.add dir c faces) CombMap.empty rows in
    CombMap.fold (fun vs c acc -> (vs,c,loc)::acc) faces [] in
  let discard_implied rows =
    let rec take kept = function
      | [] -> List.rev kept
      | r::rest ->
        if cycle_entails ?pivot (List.rev_append kept rest) loc r then take kept rest
        else take (r::kept) rest in
    take [] rows in
  let rec eliminate rows = function
    | [] -> rows
    | vars ->
      let split v =
        let upper,lower,keep = List.fold_left (fun (u,l,r) ((vs,_,_) as w) ->
            let k = try List.assoc v vs with Not_found -> !/0 in
            if k >/ !/0 then mult (!/1 // k) w::u,l,r
            else if k </ !/0 then u,mult (!/(-1) // k) w::l,r else u,l,w::r)
            ([],[],[]) rows in
        List.length upper * List.length lower + List.length keep,v,(upper,lower,keep) in
      let n,v,(upper,lower,keep) = List.hd (List.sort (fun (a,_,_) (b,_,_) -> compare a b)
          (List.map split vars)) in
      if n>limit then (
        if not reduce then raise Not_found;
        let smaller = discard_implied rows in
        if List.length smaller=List.length rows then raise Not_found;
        eliminate smaller vars)
      else
      let next = concat_map (fun u -> List.map (sum_w ~cmp_v u) lower) upper in
      eliminate (constraints (List.rev_append next keep)) (List.filter ((<>) v) vars) in
  eliminate (constraints initial) vars

let project_cycle_domain ?pivot ?(preserve_int=false) ?(premise_eqs=VarMap.empty) hidden domain loc =
  let open CycleLinear in
  let project_cycle_rows = project_cycle_rows ?pivot in
  let cmp_v = state_cmp_v in
  let eq,leq,opt,subopt = split_flatten ~cmp_v domain in
  if opt<>[] || subopt<>[] then raise Not_found;
  let int_ok v w =
    subsort_w v w ||
    (not (VarMap.is_empty premise_eqs) && subsort_w v (subst_w ~cmp_v premise_eqs w)) in
  (* A hidden integer variable bounded on only one side (all positive or all
     negative coefficients) always has an integer witness by taking a
     sufficiently large or small integer, so its bounds drop exactly.
     When bounded on both sides, Fourier-Motzkin elimination is still exact
     over the integers if every lower bound or every upper bound is an
     integer-sorted affine form ([int_ok v rhs]): the maximum of the lower
     bounds or minimum of the upper bounds supplies an integral witness. *)
  let rec eliminate_int limit hidden rows =
    let split_bounds v =
      List.fold_left (fun (lo, hi) ((vs, _, _) as row) ->
          match List.assoc_opt v vs with
          | Some k when k </ !/0 -> snd (cycle_bound v row) :: lo, hi
          | Some k when k >/ !/0 -> lo, snd (cycle_bound v row) :: hi
          | _ -> lo, hi) ([], []) rows in
    let int_vars =
      VarSet.to_seq hidden |> Seq.filter (fun v -> var_sort v = Int_sort) in
    match Seq.find (fun v ->
        let lo, hi = split_bounds v in lo = [] || hi = []) int_vars with
    | Some v ->
      let rows = List.filter (fun (vs, _, _) -> not (List.mem_assoc v vs)) rows in
      eliminate_int limit (VarSet.remove v hidden) rows
    | None ->
      let exact_two_sided =
        Seq.filter_map (fun v ->
            let lo, hi = split_bounds v in
            if List.for_all (int_ok v) lo || List.for_all (int_ok v) hi then
              Some (List.length lo * List.length hi, v)
            else None) int_vars
        |> List.of_seq
        |> List.sort (fun (a, _) (b, _) -> compare a b) in
      match exact_two_sided with
      | [] -> hidden, rows
      | (_, v) :: _ ->
        let rows = project_cycle_rows ~limit ~reduce:true [v] rows loc in
        eliminate_int limit (VarSet.remove v hidden) rows in
  let rec substitute hidden equations inequalities =
    let private_term (vs,_,_) = List.exists (fun (v,_) -> VarSet.mem v hidden) vs in
    match List.partition private_term equations with
    | [],public ->
      let rows = public @ List.map (mult !/(-1)) public @ inequalities in
      let limit = List.length rows * List.length rows in
      if not preserve_int then
        project_cycle_rows ~limit ~reduce:true (VarSet.elements hidden) rows loc
      else
        let hidden_int, hidden_num =
          VarSet.partition (fun v -> var_sort v = Int_sort) hidden in
        (* Projecting rational hidden variables first is always exact and can
           uncover integer-sorted or one-sided bounds on remaining integers. *)
        let rows =
          if VarSet.is_empty hidden_num then rows
          else project_cycle_rows ~limit ~reduce:true (VarSet.elements hidden_num) rows loc in
        let hidden_int, rows = eliminate_int limit hidden_int rows in
        (* Rational Fourier-Motzkin projection is not exact for remaining
           two-sided integer witnesses with non-integer bounds on both sides. *)
        if not (VarSet.is_empty hidden_int) then raise Not_found;
        project_cycle_rows ~limit ~reduce:true [] rows loc
    | (vs,c,lc)::others,public ->
      let candidates = List.filter_map (fun (v,k) ->
          if not (VarSet.mem v hidden) then None else
          let value = mult (!/(-1) // k) (List.remove_assoc v vs,c,lc) in
          if not preserve_int || int_ok v value then Some (v,k,value) else None) vs in
      let v,_,value = match List.find_opt (fun (_,k,_) -> abs_num k =/ !/1) candidates with
        | Some hit -> hit
        | None -> (match candidates with hit::_ -> hit | [] -> raise Not_found) in
      let replace = subst_w ~cmp_v (VarMap.singleton v value) in
      substitute (VarSet.remove v hidden) (List.rev_append (List.map replace others) public)
        (List.map replace inequalities) in
  substitute hidden eq leq

(* The tight opening of the hidden indices of [opening] under [premise],
   validated on the whole premise: on each cell where the absolute values
   have fixed signs the definitions are affine, and every residual row of
   the opening must follow. Defining rows hold identically by construction;
   rows independent of every absolute value are checked once at the root;
   signs entailed by the current cell do not branch. Coverage proved by
   fibres or projection does not give a term, so it gives no opening here. *)
let instance_opening ?lp_count ~premise ~hidden opening loc =
  let open CycleLinear in
  let cmp_v = state_cmp_v and max_cells = 64 in
  let count_point rows =
    (match lp_count with Some r -> incr r | None -> ());
    cycle_point rows in
  try
    let parent = cycle_rows premise in
    match count_point parent with
    | None -> None
    | Some root_pt ->
    let eq,leq,opt,subopt = split_flatten ~cmp_v opening in
    if opt<>[] || subopt<>[] then None else
    let prem_sb = premise_eq_subst hidden parent in
    let normalize = normalize_int_witness ~cmp_v prem_sb in
    let vars rows = List.fold_left (fun vs w -> VarSet.union vs (fvs_w w)) VarSet.empty rows in
    let pending = VarSet.inter hidden (vars (eq @ leq)) in
    let known = VarSet.diff (vars (parent @ eq @ leq)) hidden in
    let without used rows = List.filter (fun r -> not (List.memq r used)) rows in
    let rec define known pending affine_sb eq_rem leq_rem defs =
      if VarSet.is_empty pending then Some (List.rev defs, eq_rem, leq_rem) else
      (* Substitute earlier pure-affine definitions before checking sort
         validity so chains like [2 y = n ∧ k = 2 y] simplify to [k = n],
         and reduce by premise equalities so [n = 2 m] simplifies [n/2] to [m]. *)
      let expand w = subst_w ~cmp_v affine_sb w in
      let from_eq = List.find_map (fun row ->
          match VarSet.elements (VarSet.inter pending (fvs_w row)) with
          | [v] ->
            let w = expand (snd (cycle_bound v row)) in
            Option.map (fun w -> v, `Eq w, [row], []) (normalize v w)
          | _ -> None) eq_rem in
      let choice = match from_eq with Some c -> Some c | None ->
        List.find_map (fun v -> try
            let u,used = cycle_abs v known leq_rem in
            let u = expand u in
            Option.map (fun u -> v, `Abs u, [], used) (normalize v u)
          with Not_found -> None) (VarSet.elements pending) in
      match choice with
      | None -> None
      | Some (v,d,used_eq,used_leq) ->
        let affine_sb = match d with
          | `Eq w -> VarMap.add v w affine_sb
          | `Abs _ -> affine_sb in
        define (VarSet.add v known) (VarSet.remove v pending) affine_sb
          (without used_eq eq_rem) (without used_leq leq_rem) ((v,d)::defs) in
    match define known pending VarMap.empty eq leq [] with
    | None -> None
    | Some (defs, res_eq, res_leq) ->
      let fixed_sb, abs_vars = List.fold_left (fun (sb, avs) -> function
          | v, `Eq w ->
            let w = subst_w ~cmp_v sb w in
            if VarSet.is_empty (VarSet.inter (fvs_w w) avs) then
              VarMap.add v w sb, avs
            else sb, VarSet.add v avs
          | v, `Abs _ -> sb, VarSet.add v avs) (VarMap.empty, VarSet.empty) defs in
      let sub_fixed = subst_w ~cmp_v fixed_sb in
      let res_eq = List.map sub_fixed res_eq and res_leq = List.map sub_fixed res_leq in
      let is_fixed w = VarSet.is_empty (VarSet.inter (fvs_w w) abs_vars) in
      let root_eq, leaf_eq = List.partition is_fixed res_eq
      and root_leq, leaf_leq = List.partition is_fixed res_leq in
      let root_entails = cycle_entails_counterexample ?lp_count parent loc in
      let root_ok =
        List.for_all (fun w -> root_entails w = None && root_entails (mult !/(-1) w) = None) root_eq &&
        List.for_all (fun w -> root_entails w = None) root_leq in
      if not root_ok then None else
      let leaf_rows = leaf_eq @ List.map (mult !/(-1)) leaf_eq @ leaf_leq in
      let splits_left = ref (max_cells - 1) in
      let rec cells pt cell sb = function
        | [] ->
          let sub = subst_w ~cmp_v sb in
          let rows = List.map sub leaf_rows in
          if not (List.for_all (fun w -> eval_w pt w <=/ !/0) rows) then false else
          let entails = cycle_entails_counterexample ?lp_count cell loc in
          List.for_all (fun w -> entails w = None) rows
        | (v,`Eq w)::rest -> cells pt cell (VarMap.add v (subst_w ~cmp_v sb w) sb) rest
        | (v,`Abs u)::rest ->
          let u = subst_w ~cmp_v sb u in
          match u with
          | [],c,_ ->
            let w = if c >=/ !/0 then u else mult !/(-1) u in
            cells pt cell (VarMap.add v w sb) rest
          | _ ->
            let neg_u = mult !/(-1) u in
            let entails = cycle_entails_counterexample ?lp_count cell loc in
            let branch pt_pos pt_neg =
              if !splits_left <= 0 then raise Not_found;
              decr splits_left;
              cells pt_pos (neg_u::cell) (VarMap.add v u sb) rest &&
              cells pt_neg (u::cell) (VarMap.add v neg_u sb) rest in
            let val_u = eval_w pt u in
            if val_u >/ !/0 then (
              match entails neg_u with
              | None -> cells pt cell (VarMap.add v u sb) rest
              | Some ce -> branch pt (witness_point pt ce neg_u))
            else if val_u </ !/0 then (
              match entails u with
              | None -> cells pt cell (VarMap.add v neg_u sb) rest
              | Some ce -> branch (witness_point pt ce u) pt)
            else (
              match entails neg_u with
              | None -> cells pt cell (VarMap.add v u sb) rest
              | Some ce_neg ->
                match entails u with
                | None -> cells pt cell (VarMap.add v neg_u sb) rest
                | Some ce_pos ->
                  branch (witness_point pt ce_pos u) (witness_point pt ce_neg neg_u)) in
      if leaf_rows <> [] && not (cells root_pt parent VarMap.empty defs) then None else
      Some (expand_opening_defs defs)
  with Not_found | Terms.Contradiction _ -> None
     | Coefficient_overflow _ -> None

(* The rows of an opening that no choice of its hidden indices affects, once
   its equations have eliminated the hidden indices they determine. A premise
   that admits a hidden choice everywhere entails each of them. *)
let visible_rows hidden eq leq =
  let open CycleLinear in
  let rec solve public leq = function
    | [] ->
      public @ List.map (mult !/(-1)) public @
      List.filter (fun row -> VarSet.disjoint hidden (fvs_w row)) leq
    | ((vs,_,_) as row)::rest ->
      match List.find_opt (fun (v,_) -> VarSet.mem v hidden) vs with
      | None -> solve (row::public) leq rest
      | Some (v,_) ->
        let replace = subst_w ~cmp_v:state_cmp_v
            (VarMap.singleton v (snd (cycle_bound v row))) in
        solve public (List.map replace leq) (List.map replace rest) in
  solve [] leq eq

(* At a plain value alias the caller's public arguments are already known.
   Substitute those arguments before discarding the source scheme's private
   coordinates. Equality pivots can remove most of the local variables.
   The visible rows come first: projecting ten hidden indices can take minutes,
   and a premise that misses a visible row is refused without it. *)
let cycle_alias ?pivot ~budget ~premise ~hidden opening loc =
  let open CycleLinear in
  try
    let parent = cycle_rows premise in
    let entails = cycle_entails ?pivot parent loc in
    cycle_point ?pivot parent<>None &&
    let eq,leq,opt,subopt = split_flatten ~cmp_v:state_cmp_v opening in
    List.for_all entails (visible_rows hidden eq leq) &&
    (opt=[] && subopt=[] &&
     (cycle_fibres ~budget parent hidden eq leq loc ||
      Option.is_some (instance_opening ~premise ~hidden opening loc)) ||
     let premise_eqs = premise_eq_subst hidden parent in
     List.for_all entails
       (project_cycle_domain ?pivot ~preserve_int:true ~premise_eqs hidden opening loc))
  with Not_found | Terms.Contradiction _ -> false
     | Coefficient_overflow _ -> false

module Linear = struct
  include CycleLinear
  let implies_cnj_charged = implies_cnj_charged
  let cycle_rows = cycle_rows
  let cycle_point = cycle_point
  let normalize_cycle_row = normalize_cycle_row
  let cycle_entails = cycle_entails
  let cycle_bound = cycle_bound
  let cycle_abs = cycle_abs
  let cycle_coefficient = cycle_coefficient
  let cycle_fibres = cycle_fibres
  let expand_opening_defs = expand_opening_defs
  let project_cycle_rows ?reduce vars initial loc =
    project_cycle_rows ?reduce vars initial loc
  let project_cycle_domain ?preserve_int hidden domain loc =
    project_cycle_domain ?preserve_int hidden domain loc
end

type lp_reduce_mode =
  | Scale_only
  | Lp_pending
  | Lp_with_ineqs

type lp_reduce_stats = {
  mutable regions : int;
  mutable calls : int;
  mutable lp_queries : int;
  mutable pivots : int;
  mutable scale_dropped : int;
  mutable witness_hits : int;
  mutable lp_dropped_new : int;
  mutable lp_dropped_old : int;
  mutable budget_exhausted : int;
  mutable infeasible_stops : int;
}

let make_lp_reduce_stats () = {
  regions = 0;
  calls = 0;
  lp_queries = 0;
  pivots = 0;
  scale_dropped = 0;
  witness_hits = 0;
  lp_dropped_new = 0;
  lp_dropped_old = 0;
  budget_exhausted = 0;
  infeasible_stops = 0;
}

exception Lp_budget_exhausted
exception Infeasible_premises

(* The rows of a solver call imply every premise of its reducer, so infeasible
   premises refute the call. They entail this constant row. The solver finishes
   the transitive bounds of its current row, then fails on this one without
   pairing another pending row. *)
let refuted_batch = [[], !/1, dummy_loc], []

type lp_method = {
  find_point :
    avoid:VarSet.t -> CycleLinear.w list ->
    num VarMap.t * (CycleLinear.w -> num VarMap.t Lazy.t option);
  entails : avoid:VarSet.t -> CycleLinear.w list -> CycleLinear.w -> bool;
}

let seidel ~budget ~stats =
  let pivot n =
    stats.pivots <- stats.pivots + n;
    budget := !budget - n;
    if !budget <= 0 then raise Lp_budget_exhausted in
  {
    find_point = (fun ~avoid premises ->
        match cycle_point ~pivot premises with
        | None -> raise Infeasible_premises
        | Some point ->
          let counterexample =
            cone_counterexample ~pivot ~avoid premises dummy_loc in
          point, fun row ->
            Option.map (fun ce -> lazy (witness_point point ce row))
              (counterexample row));
    entails = (fun ~avoid premises ->
        let counterexample =
          cone_counterexample ~pivot ~avoid premises dummy_loc in
        fun row -> counterexample row = None);
  }

type tagged_lin = {
  idx : int;
  is_new : bool;
  can_be_premise : bool;
  lin : CycleLinear.w;
  norm_vs : (var_name * num) list;
  norm_c : num;
}

let make_pending_reducer ?(lp = seidel) ~mode ~pivot_budget ?(min_batch = 0)
    ?(allow_premise_row = fun _ -> true) ?stats () =
  let budget = ref pivot_budget in
  let stats = match stats with Some s -> s | None -> make_lp_reduce_stats () in
  let lp = lp ~budget ~stats and used = ref false in
  let lead_mon (mons, _, _) =
    match mons with (m, _) :: _ -> Some m | [] -> None in
  let linearize_row w =
    try
      let lin = CycleLinear.norm_w ~cmp_v:state_cmp_v (CycleLinear.lin_of_w w) in
      match lin with
      | [], _, _ -> None
      | _ -> Some lin
    with Not_found -> None in
  let is_eligible_premise w = can_expand_w w && allow_premise_row w in
  let to_tagged ~is_new idx w =
    match lead_mon w, linearize_row w with
    | Some m, Some lin ->
      let norm_vs, norm_c, _ = normalize_cycle_row lin in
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
       (mode <> Scale_only && !budget <= 0) ||
       List.length more_ineqn + List.length ineqn < min_batch
    then more_ineqn, ineqn
    else try
      if not !used then (
        used := true;
        stats.regions <- stats.regions + 1);
      stats.calls <- stats.calls + 1;
      let n_new = List.length more_ineqn in
      let n_old = List.length ineqn in
      let keep_new = Array.make n_new true in
      let keep_old = Array.make n_old true in
      let new_by_m = ref MonMap.empty in
      let old_by_m = ref MonMap.empty in
      let all_vars = ref VarSet.empty in
      let add_group tbl m item =
        all_vars := VarSet.union !all_vars (CycleLinear.fvs_w item.lin);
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
        if mode = Lp_with_ineqs then (
          let m = ineqs_lin_by_mon ineqs in
          MonMap.iter (fun _ rows ->
              List.iter (fun r ->
                  all_vars := VarSet.union !all_vars (CycleLinear.fvs_w r)) rows) m;
          m)
        else MonMap.empty in
      let avoid = !all_vars in
      (* Collect all distinct levels and sort descending in cmp_m. *)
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
      let drop_implied item =
        drop_item item;
        if item.is_new then stats.lp_dropped_new <- stats.lp_dropped_new + 1
        else stats.lp_dropped_old <- stats.lp_dropped_old + 1 in
      let tier0_dedup fixed_rows old_items new_items =
        let open CycleLinear in
        let fixed_idx =
          List.fold_left (fun idx row ->
              let nvs, nc, _ = normalize_cycle_row row in
              match CombMap.find_opt nvs idx with
              | Some c when c >=/ nc -> idx
              | _ -> CombMap.add nvs nc idx)
            CombMap.empty fixed_rows in
        (* Only rows eligible as premises enter [old_best] and [new_best], so
           an unexportable or dropped-parameter row never drops another row. *)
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
                  (* New eligible row strictly tightens an existing pending row. *)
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
        if items = [] || premises = [] || !budget <= 0 then items
        else
          Terms.preserving_fresh_ids (fun () ->
              try
                let base_pt, violation = lp.find_point ~avoid premises in
                let dominated = dominated_by premises in
                let witnesses = ref [base_pt] in
                let witness_count = ref 1 in
                let rec loop acc = function
                  | [] -> List.rev acc
                  | item :: rest ->
                    if List.exists (fun pt -> eval_w pt item.lin >/ !/0) !witnesses then (
                      stats.witness_hits <- stats.witness_hits + 1;
                      loop (item :: acc) rest)
                    else if dominated item.lin then (
                      drop_implied item;
                      loop acc rest)
                    else (
                      stats.lp_queries <- stats.lp_queries + 1;
                      match violation item.lin with
                      | None ->
                        drop_implied item;
                        loop acc rest
                      | Some pt ->
                        if !witness_count < 32 then (
                          witnesses := Lazy.force pt :: !witnesses;
                          incr witness_count);
                        loop (item :: acc) rest) in
                loop [] items
              with Lp_budget_exhausted ->
                stats.budget_exhausted <- stats.budget_exhausted + 1;
                List.filter (fun item ->
                    if item.is_new then keep_new.(item.idx) else keep_old.(item.idx))
                  items) in
      let premise_lins items =
        List.filter_map (fun x -> if x.can_be_premise then Some x.lin else None) items in
      let lp_prune_subset fixed_rows items =
        if items = [] || !budget <= 0 then items
        else
          Terms.preserving_fresh_ids (fun () ->
              let rec take kept = function
                | [] -> List.rev kept
                | item :: rest ->
                  let others =
                    fixed_rows @
                    premise_lins (List.rev kept) @
                    premise_lins rest in
                  if others = [] then take (item :: kept) rest
                  else
                    try
                      let entailed = lp.entails ~avoid others in
                      if dominated_by others item.lin ||
                         (stats.lp_queries <- stats.lp_queries + 1;
                          entailed item.lin)
                      then (
                        drop_implied item;
                        take kept rest)
                      else take (item :: kept) rest
                    with Lp_budget_exhausted ->
                      stats.budget_exhausted <- stats.budget_exhausted + 1;
                      List.rev_append kept (item :: rest) in
              take [] items) in
      List.iter (fun m ->
          let ineqs_L = try MonMap.find m ineqs_by_m with Not_found -> [] in
          let old_L =
            List.rev (try MonMap.find m !old_by_m with Not_found -> []) in
          let new_L =
            List.rev (try MonMap.find m !new_by_m with Not_found -> []) in
          let fixed_L = ineqs_L @ !ctx_lin in
          let old_surv, new_surv = tier0_dedup ineqs_L old_L new_L in
          let old_surv, new_surv =
            if mode = Scale_only || (new_surv = [] && not !ctx_changed) then
              old_surv, new_surv
            else
              let old_prem = premise_lins old_surv in
              let premises = fixed_L @ old_prem in
              let new_surv = lp_filter_batch premises new_surv in
              let new_prem_surv = premise_lins new_surv in
              if new_prem_surv = [] && not !ctx_changed then old_surv, new_surv
              else
                (* If multiple eligible new rows survived, prune mutual
                   redundancy among [new_surv] first; then back-prune [old_surv]
                   using only eligible premises. *)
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
      filter_arr keep_new more_ineqn, filter_arr keep_old ineqn
    with Infeasible_premises ->
      stats.infeasible_stops <- stats.infeasible_stops + 1;
      refuted_batch
