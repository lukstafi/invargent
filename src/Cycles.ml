(** Cyclic-value invariant strategies and numeric cycle guards (#24).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

open Defs
open NumDefs
open Num
open Aux
open NumLogic
open NumLinear.Linear

let (!/) i = num_of_int i

let cycle_maps params fields loc =
  let linear t = match flatten ~cmp_v:state_cmp_v (Leq (t,Cst (0,1),loc)) with
    | Leq_w row -> row | _ -> assert false in
  List.map (fun args -> varmap_of_assoc (List.map2 (fun v t -> v,linear t) params args)) fields

type cycle_domain = Outside_directions | Empty_cycle | Cycle_guard of formula

(* Exact root domain for a recursive constructor whose fields at this same
   value have affine images of the public index vector. A live guard normal
   needs one upper bound. Pull it through each field, retaining its positive
   scale. Projection chooses bounds that prove every recursive instance. *)
let affine_cycle_guard ~params ~guard ~fields loc =
  let cmp_v = state_cmp_v and zero = Cst (0,1) in
  let normalize = function [] -> raise Not_found | (_,k)::_ as vs ->
    let scale = abs_num k in List.map (fun (v,t) -> v,t // scale) vs,scale in
  try
    let rows = cycle_rows guard and maps = cycle_maps params fields loc in
    let normals rows = map_some (function [],_,_ -> None
        | vs,_,_ -> Some (fst (normalize vs))) rows in
    (* The first pullbacks include the opposite oblique normal in a
       reflection. Further pullbacks must close in the resulting library. *)
    let basis = normals rows @ concat_map (fun sb -> normals (List.map (subst_w ~cmp_v sb) rows)) maps in
    let allowed dir = match dir with
      | [v,_] -> List.mem v params
      | _ -> List.exists (fun known -> compare_comb dir known=0) basis in
    let caps = ref CombMap.empty and queue = Queue.create () and obligations = ref [] in
    let cap dir =
      if not (allowed dir) then raise Not_found;
      try CombMap.find dir !caps with Not_found ->
        let v = Terms.fresh_num_var () in
        caps := CombMap.add dir v !caps;
        Queue.add (dir,v) queue; v in
    let bound (vars,c,_) = match vars with
      | [] -> expand_cst c
      | _ -> let dir,scale = normalize vars in
        expand_w ([cap dir,scale],c,loc) in
    let require a b = obligations := Leq (a,b,loc) :: !obligations in
    List.iter (fun row -> require (bound row) zero) rows;
    while not (Queue.is_empty queue) do
      let dir,v = Queue.take queue in
      let face = dir,!/0,loc and upper = Lin (1,1,v) in
      require (expand_w face) upper;
      List.iter (fun sb -> require (bound (subst_w ~cmp_v sb face)) upper) maps
    done;
    let private_vars = CombMap.fold (fun _ v vs -> VarSet.add v vs) !caps VarSet.empty in
    match project_exists ~vars:private_vars !obligations with
    | [] -> Empty_cycle
    | [domain] -> (match satisfiable domain with
        | Right _ -> Cycle_guard domain | Left _ -> Empty_cycle)
    | _ -> Outside_directions
  with Not_found | Nonlinear_elimination -> Outside_directions
     | Failure msg when msg = "int_of_big_int" -> Outside_directions


let cycle_sqrt_upper q =
  let r = ratio_of_num q in
  let n = Ratio.numerator_ratio r and d = Ratio.denominator_ratio r in
  let product = Big_int.mult_big_int n d in
  let root = Big_int.sqrt_big_int product in
  let top = if Big_int.eq_big_int (Big_int.mult_big_int root root) product then root
    else Big_int.succ_big_int root in
  num_of_big_int top // num_of_big_int d

(* Certify the public guards and a fresh tight opening at each field. The
   single radius lies below every cap, including where the tightest cap
   changes. All implications left to the affine solver are rational. *)
let check_folded_fields ~params ~guard maps base (us,_,_ as u) (vs,_,_ as v) weight caps loc =
  let cmp_v = state_cmp_v in
  let neg w = mult !/(-1) w in
  let r = [Terms.fresh_num_var (),!/1],!/0,loc in
  let outer = List.map (fun (_,cap) -> diff ~cmp_v r cap) caps @
              List.map (fun w -> diff ~cmp_v w r) [u;neg u] @ [neg r] @ base in
  let zero_open = u::neg u::v::neg v::List.map (fun (_,cap) -> neg cap) caps @ base in
  if cycle_point zero_open=None then false else
  let entails = cycle_entails outer loc in
  let columns = List.map (fun p -> p,cycle_coefficient p us,cycle_coefficient p vs) params in
  let rec pivots = function
    | [] -> raise Not_found
    | (i,a,b)::rest ->
      try let j,c,d = List.find (fun (_,c,d) -> a */ d <>/ b */ c) rest in
          i,j,a,b,c,d,a */ d -/ b */ c
      with Not_found -> pivots rest in
  let i,j,a,b,c,d,det = pivots columns in
  let components (ws,_,_ as w) =
    let l = cycle_coefficient i ws and h = cycle_coefficient j ws in
    let m = (l */ d -/ b */ h) // det and n = (a */ h -/ l */ c) // det in
    m,n,diff ~cmp_v w (sum_w ~cmp_v (mult m u) (mult n v)) in
  let inv_scale = cycle_sqrt_upper (!/1 // weight) in
  let support w = entails w ||
    let m,n,remainder = components w in
    let test m n =
      let rest = diff ~cmp_v w (sum_w ~cmp_v (mult m u) (mult n v)) in
      entails (sum_w ~cmp_v rest (mult (cycle_sqrt_upper (m */ m +/ n */ n // weight)) r)) in
    test m n || List.exists (fun (_,cap) ->
        (* Remove the slack direction of this cap before taking a support
           in the measured plane. This also works after affine reindexing. *)
        let a,b,(vs,c,_) = components cap and ws,k,_ = remainder in
        let factors = map_some (fun (p,d) -> let v = cycle_coefficient p ws in
            if v =/ !/0 then None else Some (v // d)) vs in
        let factors = if c =/ !/0 then factors else k // c :: factors in
        List.exists (fun f -> test (m -/ f */ a) (n -/ f */ b)) factors) caps in
  List.for_all support (cycle_rows guard) && List.for_all (fun sb ->
      let sub = subst_w ~cmp_v sb in
      let a,b,off1 = components (sub u) and c,d,off2 = components (sub v) in
      let gain2 = max_num (a */ a +/ weight */ c */ c) (b */ b // weight +/ d */ d) +/
                  inv_scale */ abs_num (a */ b +/ weight */ c */ d) in
      let gain = cycle_sqrt_upper gain2 in
      zero_p off1 && zero_p off2 && List.for_all support (List.map sub base) &&
      List.for_all (fun (s,cap) -> entails (diff ~cmp_v
          (mult (gain */ (!/1 +/ s */ s // (!/2 */ weight))) r) (sub cap))) caps) maps

(* A definition of a hidden index: a linear term, or the absolute value of
   one. Each term mentions only known indices and earlier definitions. *)

let with_folded_domain ~params domain loc check =
  let cmp_v = state_cmp_v and public = vars_of_list params in
  let eq,leq,opt,subopt = split_flatten ~cmp_v domain in
  if opt<>[] || subopt<>[] then raise Not_found;
  let is_public w = VarSet.subset (fvs_w w) public in
  let deq,eq = List.partition is_public eq and dleq,leq = List.partition is_public leq in
  let base = deq @ List.map (mult !/(-1)) deq @ dleq in
  let hidden = VarSet.diff (fvs_formula domain) public in
  let starts = map_some (fun v -> try let u,used = cycle_abs v public leq in Some (v,u,used)
      with Not_found -> None) (VarSet.elements hidden) in
  let without used rows = List.filter (fun row -> not (List.memq row used)) rows in
  let finish defs x y c s weight u v rows =
    let wedge,terminal = List.partition (fun (vs,_,_) -> cycle_coefficient x vs </ !/0) rows in
    match wedge,terminal with
    | [wedge],_::_ ->
      let cy,(slope,offset,_) = cycle_bound y wedge in
      let k = match slope with [p,k] when p=x && offset =/ !/0 && cy >/ !/0 -> k
        | _ -> raise Not_found in
      let cap row =
        let cx,(vs,b,lc) = cycle_bound x row in
        let a = minus_num (cycle_coefficient y vs) in
        let bound = List.remove_assoc y vs,b,lc in
        if cx <=/ !/0 || not (is_public bound) || a </ !/0 ||
           (weight -/ a */ a) */ k >/ !/2 */ a then raise Not_found;
        a,bound in
      if k */ c >=/ s && check base u v weight (List.map cap terminal)
      then Some (List.rev defs) else None
    | _ -> None in
  let rec chain defs fresh x y previous u v eq leq =
    match eq,previous with
    | [],Some (c,s,weight) when VarSet.is_empty fresh ->
      (try finish defs x y c s weight u v leq with Not_found -> None)
    | [],_ -> None
    | _ -> List.find_map (fun ((vs,b,_) as row) ->
        try
          let next = match List.filter (fun (p,_) -> p<>x && p<>y) vs with
            | [p,_] when VarSet.mem p fresh && b =/ !/0 -> p | _ -> raise Not_found in
          let _,((terms,_,_) as rhs) = cycle_bound next row in
          let c = cycle_coefficient x terms and b = cycle_coefficient y terms in
          if c <=/ !/0 || c >=/ !/1 || b <=/ !/0 then raise Not_found;
          let s = (!/1 -/ c */ c) // b in
          let weight = b // s in
          let fits = match previous with None -> c */ c <=/ b */ s | Some (pc,ps,prior) ->
              weight =/ prior && ps */ (c */ c -/ b */ s) <=/ !/2 */ pc */ c */ s in
          if not fits then raise Not_found;
          let raw = norm_w ~cmp_v ([y,c;x,minus_num s],!/0,loc) in
          let allowed = vars_of_list [x;y] in
          List.find_map (fun p -> try
              if p=next then raise Not_found;
              let w,used = cycle_abs p allowed leq in
              if equal_w ~cmp_v w raw || equal_w ~cmp_v w (mult !/(-1) raw) then
                let defs = (p, `Abs w) :: (next, `Eq rhs) :: defs in
                chain defs (VarSet.remove p (VarSet.remove next fresh)) next p (Some (c,s,weight)) u v
                  (without [row] eq) (without used leq)
              else None
            with Not_found -> None) (VarSet.elements fresh)
        with Not_found -> None) eq in
  List.find_map (fun (x,u,rx) -> List.find_map (fun (y,v,ry) ->
      if x=y then None else
      let defs = [y, `Abs v; x, `Abs u] in
      chain defs (VarSet.remove y (VarSet.remove x hidden)) x y None u v eq (without (rx @ ry) leq))
      starts) starts


let folded_cycle_defs ~params ~guard maps domain loc =
  try
    with_folded_domain ~params domain loc (fun base u v weight caps ->
        check_folded_fields ~params ~guard maps base u v weight caps loc)
  with Not_found | Terms.Contradiction _ -> None
     | Failure msg when msg = "int_of_big_int" -> None

let folded_cycle ~params ~guard maps domain loc =
  folded_cycle_defs ~params ~guard maps domain loc <> None

let is_folded_domain ~params domain loc =
  try with_folded_domain ~params domain loc (fun _ _ _ _ _ -> true) <> None
  with Not_found -> false

let linear_cycle_check ?pivot ?make_charge ~guard maps cell_rows loc =
  let guard_rows = cycle_rows guard in
  let budget () = match make_charge with
    | None -> pivot, ignore
    | Some mk ->
      let charge = mk () in
      Some (fun n -> Option.iter (fun p -> p n) pivot; charge n),
      (fun () -> charge 1) in
  let parents = List.filter (fun rs ->
      let pivot, _ = budget () in cycle_point ?pivot rs<>None) cell_rows in
  if parents=[] then false else
  let children = List.map (fun sb -> List.map (List.map (subst_w ~cmp_v:state_cmp_v sb)) cell_rows) maps in
  List.for_all (fun parent ->
      let includes rows =
        let pivot, on_row = budget () in
        let entails = cycle_entails ?pivot parent loc in
        List.for_all (fun row -> on_row (); entails row) rows in
      includes guard_rows && List.for_all (List.exists includes) children) parents

(* For one required field T, look for a second-order orbit of the guard g.
   If (T-r)(T-a)g=0 with r>=a>0, safety along T^n implies (T-a)g<=0:
   divide by r^n when r>a, or by n*r^(n-1) at a repeated root. *)
let quadratic_cycle_limit sb g =
  let cmp_v = state_cmp_v in
  let pull = subst_w ~cmp_v sb and minus = diff ~cmp_v in
  let coefficient (vs,_,_) = match vs with
    | (v,_)::_ -> (fun (xs,_,_) -> cycle_coefficient v xs)
    | [] -> (fun (_,c,_) -> c) in
  if zero_p g then None else
  let next = pull g in
  let after = pull next and first = coefficient g in
  let u = first next // first g and v = first after // first g in
  let h = minus next (mult u g) in
  if zero_p h then None else
  let second = coefficient h in
  let k = minus after (mult v g) in
  let trace = second k // second h in
  if not (equal_w ~cmp_v k (mult trace h)) then None else
  let disc = trace */ trace +/ !/4 */ (v -/ trace */ u) in
  if disc </ !/0 then None else
  let root = cycle_sqrt_upper disc in
  let a = (trace -/ root) // !/2 in
  if root */ root <>/ disc || a <=/ !/0 then None
  else Some (minus next (mult a g))

(* Each queued row is necessary at the root of the recursive value. Pull
   it back through every required field. Once the queue is empty, the
   retained rows form an inductive domain containing every possible typing. *)
let word_cycle_guard ~params ~guard ~fields loc =
  let cmp_v = state_cmp_v and fuel = ref !GuardBudget.abd_timeout_count in
  let spend n = if n > !fuel then raise Not_found else fuel := !fuel - n in
  try
    let maps = cycle_maps params fields loc and initial = cycle_rows guard in
    let rec close rows frontier = match frontier with
      | [] ->
        if cycle_point ~pivot:spend rows=None then Empty_cycle
        else if linear_cycle_check ~pivot:spend ~guard maps [rows] loc then
          Cycle_guard (List.rev_map (fun w -> Leq (expand_w w,Cst (0,1),loc)) rows)
        else Outside_directions
      | _ ->
        let pull (rows,next) row =
          List.fold_left (fun (rows,next) sb ->
              spend 1;
              let image = subst_w ~cmp_v sb row in
              if cycle_entails ~pivot:spend rows loc image then rows,next
              else image::rows,image::next) (rows,next) maps in
        let rows,next = List.fold_left pull (rows,[]) frontier in
        if next<>[] && cycle_point ~pivot:spend rows=None then Empty_cycle
        else close rows (List.rev next) in
    (try close initial initial with Not_found ->
       fuel := !GuardBudget.abd_timeout_count;
       let add rows row = List.fold_left (fun rows sb ->
           spend 1;
           match quadratic_cycle_limit sb row with
           | Some limit when not (cycle_entails ~pivot:spend (initial @ rows) loc limit) -> limit::rows
           | _ -> rows) rows maps in
       match List.fold_left add [] initial with
       | [] -> Outside_directions
       | limits -> let seed = initial @ limits in close seed seed)
  with Not_found | Terms.Contradiction _ -> Outside_directions
     | Failure msg when msg="int_of_big_int" -> Outside_directions

(* At a plain value alias the caller's public arguments are already known.
   Substitute those arguments before discarding the source scheme's private
   coordinates. Equality pivots can remove most of the local variables. *)

let quadratic_cycle_coordinates guard maps loc =
  let cmp_v = state_cmp_v in
  let sb,g = match maps,cycle_rows guard with
    | [sb],[g] -> sb,g | _ -> raise Not_found in
  let delta row = diff ~cmp_v (subst_w ~cmp_v sb row) row in
  let first = delta g in
  let accel = match delta first with
    | [],c,_ when c </ !/0 -> minus_num c | _ -> raise Not_found in
  sum_w ~cmp_v ([],!/1 // !/2,loc) (mult (!/1 // accel) first), mult (!/(-2) // accel) g

let quadratic_fold witness n z x loc =
  let minus = diff ~cmp_v:state_cmp_v and plus = sum_w ~cmp_v:state_cmp_v in
  let scalar c = [],c,loc in
  let rec fold n z x rows =
    if n =/ !/1 then mult !/(-1) x :: minus (minus (mult !/2 z) (scalar !/1)) x :: rows
    else
      let c = n // !/2 in
      let d = minus z (scalar c) in
      let u = witness d in
      let next = plus (minus x (mult n z)) (scalar (c */ c)) in
      fold c u next (minus d u :: minus (mult !/(-1) d) u :: rows) in
  fold n z x [minus z (scalar n)]

(* Recognize the whole written lift up to row order, positive scaling and
   renaming, and return its tight-opening definitions in dependency order.
   Extra constraints could prevent a fresh opening at the child. *)
let quadratic_fold_defs ~guard maps hidden domain loc =
  try
    let z,x = quadratic_cycle_coordinates guard maps loc in
    let minus = diff ~cmp_v:state_cmp_v and equal = equal_w ~cmp_v:state_cmp_v in
    let actual = List.map normalize_cycle_row (cycle_rows domain) in
    let has rows w = List.exists (equal (normalize_cycle_row w)) rows in
    let remaining = ref hidden and defs = ref [] in
    let witness d =
      let variable v = [v,!/1],!/0,loc in
      let v = List.find (fun v -> let u = variable v in
          has actual (minus d u) && has actual (minus (mult !/(-1) d) u)) (VarSet.elements !remaining) in
      remaining := VarSet.remove v !remaining;
      defs := (v, `Abs d) :: !defs;
      variable v in
    let n = power_num !/2 (!/(VarSet.cardinal hidden)) in
    let expected = List.map normalize_cycle_row (quadratic_fold witness n z x loc) in
    if List.for_all (has actual) expected && List.for_all (has expected) actual
    then Some (List.rev !defs)
    else None
  with Not_found | Terms.Contradiction _ -> None
     | Failure msg when msg = "int_of_big_int" -> None

let replay_quadratic_fold ~guard maps hidden domain loc =
  quadratic_fold_defs ~guard maps hidden domain loc <> None

let cycle_fold_opening ~params ~guard ~fields domain loc =
  try
    let hidden = VarSet.diff (fvs_formula domain) (vars_of_list params) in
    if VarSet.is_empty hidden then None else
    let maps = cycle_maps params fields loc in
    match quadratic_fold_defs ~guard maps hidden domain loc with
    | Some defs -> Some (expand_opening_defs defs)
    | None -> Option.map expand_opening_defs (folded_cycle_defs ~params ~guard maps domain loc)
  with Not_found | Terms.Contradiction _ -> None
     | Failure msg when msg = "int_of_big_int" -> None

(* Check a union of convex cells directly against the constructor. A field
   can use a different cell at its child. Projecting the hidden coordinates
   lets a child choose its own witnesses. *)
let replay_cycle ~params ~guard ~fields domain loc =
  let cmp_v = state_cmp_v in
  let maps = cycle_maps params fields loc in
  let check cells =
    try
      let children = List.map (fun sb -> List.map (fun cell ->
          List.map (fun row -> Leq (expand_w (subst_w ~cmp_v sb row),Cst (0,1),loc))
            (cycle_rows cell)) cells) maps in
      let feasible = map_some (fun cell -> match satisfiable cell with
          | Left _ -> None | Right state -> Some state) cells in
      let entails state goal =
        implies_cnj_charged ~charge:(GuardBudget.search_row_charge "replay_cycle.implies") state goal in
      feasible<>[] && List.for_all (fun state ->
          entails state guard && List.for_all (List.exists (entails state)) children)
        feasible
    with Not_found -> false in
  (* Linear domains stay in rational LP entailment so dense polyhedra do not
     blow up Fourier-Motzkin; non-linear or extremum guards raise [Not_found]
     in [cycle_rows] and fall back to [check]. Each implication check gets its
     own row budget, matching [check]. *)
  let linear_check cell_rows =
    linear_cycle_check
      ~make_charge:(fun () -> GuardBudget.search_row_charge "replay_cycle.implies")
      ~guard maps cell_rows loc in
  let validate cells =
    try linear_check (List.map cycle_rows cells)
    with Not_found -> check cells in
  try
    let hidden = VarSet.diff (fvs_formula domain) (vars_of_list params) in
    if VarSet.is_empty hidden then validate [domain] else
    replay_quadratic_fold ~guard maps hidden domain loc ||
    (try folded_cycle ~params ~guard maps domain loc with Not_found -> false) ||
    (try validate [domain] with Projection_limit _ -> false) ||
    (* A projected face can have larger coefficients than every source atom.
       Keep it in rational arithmetic when it is used only for this proof. *)
    (try linear_check [project_cycle_domain ~preserve_int:true hidden domain loc]
     with Not_found -> validate (project_exists ~vars:hidden domain))
  with Terms.Contradiction _ | Projection_limit _ | Nonlinear_elimination -> false
     | Failure msg when msg = "int_of_big_int" -> false

module RateMap = Map.Make (struct type t = num let compare = compare_num end)

let cycle_det (a,b,c) (d,e,f) (g,h,i) =
  a */ (e */ i -/ f */ h) -/ b */ (d */ i -/ f */ g) +/ c */ (d */ h -/ e */ g)

(* Homogenize each caller and take the section T + lambda = 1. The cone
   bounds on both measured axes make this a bounded three-dimensional
   polytope. lambda=0 includes recession directions. A convex norm fits an
   affine cap on the whole section iff it fits at all its vertices. *)
let cycle_radial_vertices ~params ~express ~weight demands loc =
  let public = vars_of_list params and fuel = ref !GuardBudget.abd_timeout_count in
  let vertices demand =
    let hidden = VarSet.diff (fvs_formula demand) public in
    let constraints = project_cycle_domain hidden demand loc in
    let rows = List.map (fun w -> let a,b,t,c = express w in
        (a,b,c -/ t),minus_num t) constraints in
    let rows = ((!/0,!/0,!/(-1)),!/0)::((!/0,!/0,!/1),!/1)::rows in
    let rec pairs f = function [] -> () | h::rest -> List.iter (f h) rest; pairs f rest in
    let found = ref [] in
    let rec triples = function
      | [] -> ()
      | ((a,b,c),rhs)::rest ->
        pairs (fun ((d,e,f),rhs2) ((g,h,i),rhs3) ->
            decr fuel; if !fuel<0 then raise Not_found;
            let col1 = a,d,g and col2 = b,e,h and col3 = c,f,i in
            let det = cycle_det col1 col2 col3 in
            if det <>/ !/0 then (
              let rhs = rhs,rhs2,rhs3 in
              let x = cycle_det rhs col2 col3 // det and y = cycle_det col1 rhs col3 // det
              and z = cycle_det col1 col2 rhs // det in
              if List.for_all (fun ((a,b,c),k) -> a*/x +/ b*/y +/ c*/z <=/ k) rows then
                found := (x*/x +/ weight*/y*/y,!/1 -/ z,z)::!found)) rest;
        triples rest in
    triples rows;
    if !found=[] then raise Not_found;
    !found in
  concat_map vertices demands

(* Synthesize a folded disk with a conical cap at zero slack and future
   guard caps at positive slack. The proposal is replayed on every field
   and must supply witnesses for each written caller before publication. *)
let planar_cycle_guard ~exact_only ~params ~guard ~fields ~demands loc =
  let cmp_v = state_cmp_v and zero = Cst (0,1) in
  let row xs c = norm_w ~cmp_v (xs,c,loc) in
  let variable v = row [v,!/1] !/0 in
  let le w = Leq (expand_w w,zero,loc) in
  let equal w = Eq (expand_w w,zero,loc) in
  let neg w = mult !/(-1) w in
  try
    if List.length params<>3 || (demands=[] && not exact_only) then raise Not_found;
    let maps = cycle_maps params fields loc and guards = cycle_rows guard in
    let callers = List.map cycle_rows demands in
    if not (List.for_all (fun rs -> cycle_point rs<>None &&
        List.for_all (cycle_entails rs loc) guards) callers) then raise Not_found;
    let coordinates (vs,_,_) = match List.map (fun p -> cycle_coefficient p vs) params with
      | [x;y;z] -> x,y,z | _ -> raise Not_found in
    let matrix sb = List.map (fun p -> coordinates (VarMap.find p sb)) params in
    let volume = function [x;y;z] -> abs_num (cycle_det x y z) | _ -> raise Not_found in
    let neutral_possible = exact_only && List.exists (fun sb -> volume (matrix sb) =/ !/1) maps in
    let periodic_trace tr = List.exists ((=/) tr) [!/(-2);!/(-1);!/0;!/1;!/2] in
    let plus = sum_w ~cmp_v and minus = diff ~cmp_v in
    let propose sb g =
        (* On a conjugate of (rotation, expanding slack), the determinant
           gives the real rate. The quadratic factor of the characteristic
           polynomial separates the rotating guard from the slack and centre. *)
        let rows = matrix sb in
        let rate = volume rows and trace = match rows with [(a,_,_);(_,b,_);(_,_,c)] ->
            a +/ b +/ c | _ -> raise Not_found in
        let twice = trace -/ rate in
        if rate <=/ !/1 || abs_num twice >=/ !/2 then raise Not_found;
        if exact_only && not neutral_possible && not (periodic_trace twice) then raise Not_found;
        let act = subst_w ~cmp_v sb in
        let once = act g in
        let real = plus (minus (act once) (mult twice once)) g in
        let factor = rate */ rate -/ twice */ rate +/ !/1 in
        let slack = mult (!/(-1) // ((rate -/ !/1) */ factor)) (minus (act real) real) in
        let centre = mult (!/1 // (!/2 -/ twice)) (plus real (mult factor slack)) in
        (match centre with [],_,_ -> () | _ -> raise Not_found);
        let u = plus (minus g centre) slack in
        let cosine = twice // !/2 in
        let sin2 = !/1 -/ cosine */ cosine in
        let scale = cycle_sqrt_upper sin2 in
        let v = mult (!/1 // scale) (minus (act u) (mult cosine u)) in
        let weight = scale */ scale // sin2 in
        let col1 = coordinates u and col2 = coordinates v and col3 = coordinates slack in
        let volume = cycle_det col1 col2 col3 in
        if volume =/ !/0 then raise Not_found;
        let express w =
          let column = coordinates w in
          let a = cycle_det column col2 col3 // volume and b = cycle_det col1 column col3 // volume
          and t = cycle_det col1 col2 column // volume in
          match minus w (plus (mult a u) (plus (mult b v) (mult t slack))) with
          | [],c,_ -> a,b,t,c | _ -> raise Not_found in
        let actions = List.map (fun field ->
            let image base = express (subst_w ~cmp_v field base) in
            let a,b,t,c = image slack in
            if a <>/ !/0 || b <>/ !/0 || c <>/ !/0 || t </ !/1 || (not exact_only && t =/ !/1)
            then raise Not_found;
            let plane w = match image w with a,b,t,c when t =/ !/0 && c =/ !/0 -> a,b
              | _ -> raise Not_found in
            let a,b = plane u and c,d = plane v in
            if a */ a +/ weight */ c */ c <>/ !/1 || b */ b +/ weight */ d */ d <>/ weight ||
               a */ b +/ weight */ c */ d <>/ !/0 then raise Not_found;
            t,(a,b,c,d)) maps in
        let rates = List.map fst actions in
        let push growth w queue =
          let group = try RateMap.find growth queue with Not_found -> [] in
          RateMap.add growth (w::group) queue in
        let advance growth w queue =
          List.fold_left2 (fun q sb r -> push (growth */ r) (subst_w ~cmp_v sb w) q) queue maps rates in
        if exact_only then (
          (* At negative slack, repeated use of an expanding field violates
             g: the measured component stays bounded and the slack diverges.
             For a finite orbit, the least-growth word at each normal gives
             its strongest guard on nonnegative slack. *)
          if List.exists (fun w -> let _,_,t,_ = express w in t >/ !/0) guards then raise Not_found;
          let neutral = map_some (fun (r,m) -> if r =/ !/1 then Some m else None) actions in
          let reflections = List.filter (fun (a,b,c,d) -> a*/d -/ b*/c </ !/0) neutral in
          let moves_forever = List.exists (fun (a,b,c,d) ->
              a*/d -/ b*/c >/ !/0 && not (periodic_trace (a +/ d))) neutral ||
            List.exists (fun (a,b,c,d) -> List.exists (fun (e,f,g,h) ->
                not (periodic_trace (a*/e +/ b*/g +/ c*/f +/ d*/h))) reflections) reflections in
          if moves_forever then (
            (* At each fixed slack the neutral rotation bounds the entire
               plane by the orbit of g. Its only invariant polygon is {0}.
               Every polyhedral typing must therefore lie on the slack axis. *)
            let rows = [u;neg u;v;neg v;neg slack] @ guards in
            if linear_cycle_check ~guard maps [rows] loc
            then Some (equal u :: equal v :: le (neg slack) :: guard) else None)
          else
          let rec close seen rows queue =
            if RateMap.is_empty queue then
              let rows = neg slack :: rows in
              if linear_cycle_check ~guard maps [rows] loc then Some (List.rev_map le rows) else None
            else
              let growth,frontier = RateMap.min_binding queue in
              let add (seen,rows,queue) w =
                let a,b,t,c = express w in
                let key = row (List.map2 (fun p k -> p,k) params [a;b;t // growth]) c in
                if List.exists (equal_w ~cmp_v key) seen then seen,rows,queue else (
                  (* A finite rational planar isometry group has at most
                     twelve elements, including its reflections. *)
                  if List.length seen >= 12 * List.length guards then raise Not_found;
                  key::seen,w::rows,advance growth w queue) in
              let seen,rows,queue = List.fold_left add (seen,rows,RateMap.remove growth queue) frontier in
              close seen rows queue in
          close [] [] (RateMap.singleton (!/1) guards))
        else
        let rate = List.fold_left min_num (List.hd rates) (List.tl rates) in
        let caps = map_some (fun guard ->
            let a,b,t,c = express guard in
            let normal = cycle_sqrt_upper (a */ a +/ b */ b // weight) in
            if normal =/ !/0 then None else (
              if t >/ !/0 || c >/ !/0 then raise Not_found;
              Some (minus_num c,minus_num t,normal))) guards in
        if caps=[] then raise Not_found;
        let requested w = List.for_all (fun rs -> cycle_entails rs loc w) callers in
        if not (requested (neg slack)) then raise Not_found;
        let axes = [u;neg u;v;neg v] in
        let rec box k =
          if k >/ !/max_int // !/2 then raise Not_found;
          if List.for_all (fun axis -> requested (diff ~cmp_v axis (mult k slack))) axes
          then mult ((!/1 +/ weight) */ k) slack else box (!/2 */ k) in
        let cone = box !/1 in
        let bounds growth = cone :: List.map (fun (c,k,normal) ->
            mult (!/1 // normal) (plus (mult (k */ growth) slack) (row [] c))) caps in
        let x0 = Terms.fresh_num_var () and y0 = Terms.fresh_num_var () in
        let absolute v w = List.map (fun side -> le (diff ~cmp_v side (variable v))) [w;neg w] in
        let start = guard @ [le (neg slack)] @ absolute x0 u @ absolute y0 v in
        let rec fold bounds a prevx prevy atoms =
          let z = weight */ a */ a in
          let c = (!/1 -/ z) // (!/1 +/ z) and s = !/2 */ a // (!/1 +/ z) in
          let i = Terms.fresh_num_var () and j = Terms.fresh_num_var () in
          let next = equal (row [i,!/1;prevx,minus_num c;prevy,minus_num (weight */ s)] !/0) ::
                     absolute j (row [prevy,c;prevx,minus_num s] !/0) in
          let atoms = List.rev_append next atoms in
          let cap = row [i,!/1;j,weight */ a] !/0 in
          let terminal = le (row [j,c;i,minus_num s] !/0) ::
              List.map (fun bound -> le (diff ~cmp_v cap bound)) bounds in
          let candidate = List.rev_append atoms terminal in
          if folded_cycle ~params ~guard maps candidate loc then (
            let hidden = VarSet.diff (fvs_formula candidate) (vars_of_list params) in
            let eq,leq,_,_ = split_flatten ~cmp_v candidate in
            if List.for_all (fun caller ->
                cycle_fibres ~budget:!GuardBudget.abd_timeout_count
                  caller hidden eq leq loc) callers
            then candidate else fold bounds (a // !/2) i j atoms)
          else fold bounds (a // !/2) i j atoms in
        let certificate growth prefix =
          fold (bounds growth) (!/1 // !/2) x0 y0 (List.rev_append (List.map le prefix) (List.rev start)) in
        let vertices = try Some (cycle_radial_vertices ~params ~express ~weight demands loc)
          with Not_found -> None in
        let fits strict growth points = List.for_all (fun (q,t,z) ->
            q =/ !/0 || List.for_all (fun (c,k,n) ->
                let rhs = c */ z +/ k */ growth */ t in
                let lhs = n */ n */ q and bound = rhs */ rhs in
                if strict then lhs </ bound else lhs <=/ bound) caps) points in
        (* Preserve a tight opening on the one-step boundary whenever the
           rational fold can realize it. Strict radial headroom is sufficient. *)
        let first = if (match vertices with Some vs -> fits false rate vs | None -> true)
          then (try Some (certificate rate []) with Failure msg when msg="int_of_big_int" -> None)
          else None in
        match first,vertices with Some _,_ | None,None -> first
        | None,Some points ->
          let fuel = ref !GuardBudget.abd_timeout_count in
          let extend growth w queue =
            fuel := !fuel - List.length maps; if !fuel<0 then raise Not_found;
            advance growth w queue in
          let rec visit retained extra queue =
            if RateMap.is_empty queue then (
              (* Every successor already follows from the retained guards. *)
              let exact = guard @ (le (neg slack)::List.rev_map le extra) in
              if linear_cycle_check ~guard maps [cycle_rows exact] loc then Some exact else None)
            else
              let growth,frontier = RateMap.min_binding queue in
              if growth >/ rate && fits true growth points then Some (certificate growth extra) else
              let queue = RateMap.remove growth queue in
              let keep (retained,extra,queue) w =
                if cycle_entails retained loc w then retained,extra,queue
                else if not (requested w) then raise Not_found
                else w::retained,w::extra,extend growth w queue in
              let retained,extra,queue = List.fold_left keep (retained,extra,queue)
                  (unique_sorted ~cmp:(compare_w ~cmp_v) frontier) in
              visit retained extra queue in
          visit (neg slack::guards) [] (List.fold_left (fun q w -> extend !/1 w q) RateMap.empty guards)
    in
    let rec choices = function
      | [] -> None
      | (sb,g)::rest ->
        match (try propose sb g with Not_found -> None
                 | Failure msg when msg="int_of_big_int" -> None) with
        | Some _ as result -> result | None -> choices rest in
    let try_maps sbs = choices (concat_map (fun sb -> List.map (fun g -> sb,g) guards) sbs) in
    (match try_maps maps with Some _ as found -> found | None ->
       let compose a b = VarMap.map (subst_w ~cmp_v a) b in
       let products = concat_map (fun a -> map_some (fun b -> if a==b then None else
           Some (compose a b)) maps) maps in
       match try_maps products with Some _ as found -> found | None ->
       if not neutral_possible then None else
       (* Two neutral reflections can supply the turn while a third field
          supplies the expanding direction required to separate the frame. *)
       let turn sb = match matrix sb with
         | [((a,_,_) as x);((_,b,_) as y);((_,_,c) as z)] ->
           cycle_det x y z =/ !/1 && abs_num (a +/ b +/ c -/ !/1) </ !/2
         | _ -> false in
       let rotations = List.filter turn products in
       let rec expanding = function [] -> None | sb::rest ->
         if volume (matrix sb) <=/ !/1 then expanding rest else
         match try_maps (List.map (compose sb) rotations) with
         | Some _ as found -> found | None -> expanding rest in
       expanding maps)
  with Not_found | Terms.Contradiction _ -> None
     | Failure msg when msg="int_of_big_int" -> None

let exact_planar_cycle_guard ~params ~guard ~fields loc =
  planar_cycle_guard ~exact_only:true ~params ~guard ~fields ~demands:[] loc

let quadratic_caller_guard ~params ~guard ~fields ~demands loc =
  let fuel = ref !GuardBudget.abd_timeout_count in
  let spend () = decr fuel; if !fuel<0 then raise Not_found in
  let atom w = Leq (expand_w w,Cst (0,1),loc) in
  try
    let z,x = quadratic_cycle_coordinates guard (cycle_maps params fields loc) loc in
    let u = Terms.fresh_num_var () and v = Terms.fresh_num_var () in
    let link i w = Eq (Lin (1,1,i),expand_w w,loc) in
    let largest = ref !/1 in
    let caller demand =
      let relation = link u z :: link v x :: demand in
      let hidden = VarSet.remove u (VarSet.remove v (fvs_formula relation)) in
      let rows = List.map (fun (vs,c,_) -> cycle_coefficient u vs,cycle_coefficient v vs,c)
          (project_cycle_domain hidden relation loc) in
      (* The axes split even a strip or a whole line into pointed cells.
         Every vertex lies at a pair of boundaries; rays parallel a boundary.
         Evaluate the worst integer tangent at a nearest nonnegative integer. *)
      let boundaries = (!/1,!/0,!/0)::(!/0,!/1,!/0)::rows in
      let feasible z x = List.for_all (fun (a,b,c) -> a*/z +/ b*/x +/ c <=/ !/0) rows in
      let ray z x =
        if (z >/ !/0 || x </ !/0) &&
           List.for_all (fun (a,b,_) -> a*/z +/ b*/x <=/ !/0) rows then raise Not_found in
      let found = ref false in
      let rec pairs = function
        | [] -> ()
        | (a,b,c)::rest ->
          List.iter (fun (d,e,f) ->
              spend ();
              let det = a*/e -/ b*/d in
              if det <>/ !/0 then (
                let z = (b*/f -/ c*/e) // det and x = (c*/d -/ a*/f) // det in
                if feasible z x then (
                  let k = max_num !/0 (floor_num (z +/ !/1 // !/2)) in
                  if x </ !/2 */ k */ z -/ k */ k then raise Not_found;
                  found := true;
                  largest := max_num !largest z))) rest;
          pairs rest in
      pairs boundaries;
      if !found then List.iter (fun (a,b,_) -> ray b (minus_num a); ray (minus_num b) a) boundaries;
      !found in
    let live = List.map caller demands in
    if not (List.mem true live) then raise Not_found;
    let rec horizon n = if n >=/ !largest then n else (spend (); horizon (!/2 */ n)) in
    let fresh _ = [Terms.fresh_num_var (),!/1],!/0,loc in
    Some (List.rev_map atom (quadratic_fold fresh (horizon !/1) z x loc))
  with Not_found | Terms.Contradiction _ -> None
     | Failure msg when msg="int_of_big_int" -> None

let folded_caller_guard ~params ~guard ~fields ~demands loc =
  match planar_cycle_guard ~exact_only:false ~params ~guard ~fields ~demands loc with
  | Some _ as result -> result
  | None -> quadratic_caller_guard ~params ~guard ~fields ~demands loc

(* A guard a.p <= b*t+c with b>0 and c>=0 licenses the cone
   ||p||_infty <= (b/||a||_1)*t. Try both signs of each public coordinate
   as t. Only a cone preserved by every actual field is a usable seed. *)
let caller_cycle_guard ~params ~guard ~fields ~demands loc =
  let cmp_v = state_cmp_v in
  let unique = unique_sorted ~cmp:(compare_w ~cmp_v) in
  let atom w = Leq (expand_w w,Cst (0,1),loc) in
  try
    let states = map_some (fun d -> match satisfiable d with
        | Left _ -> None | Right state -> Some state) demands in
    if states=[] then raise Not_found;
    let guards = cycle_rows guard and maps = cycle_maps params fields loc in
    let covered states rows =
      let atoms = List.map atom rows in List.filter (fun s -> implies_cnj s atoms) states in
    let seed t sign =
      let caps = map_some (fun (vs,c,_) ->
          let b = try minus_num (sign */ List.assoc t vs) with Not_found -> !/0 in
          let norm = List.fold_left (fun a (v,k) -> if v=t then a else a +/ abs_num k) !/0 vs in
          if c >/ !/0 || b </ !/0 || (norm >/ !/0 && b =/ !/0) then raise Not_found;
          if norm =/ !/0 then None else Some (b // norm)) guards in
      let radius = match caps with [] -> raise Not_found | r::rs -> List.fold_left min_num r rs in
      let face v s = norm_w ~cmp_v ([v,s; t,minus_num (sign */ radius)],!/0,loc) in
      let cone = concat_map (fun v -> if v=t then [] else [face v !/1; face v !/(-1)]) params in
      if replay_cycle ~params ~guard ~fields (List.map atom cone) loc then Some cone else None in
    let seeds = concat_map (fun t -> map_some (fun sign ->
        try seed t sign with Not_found -> None) [!/1;!/(-1)]) params in
    if seeds=[] then raise Not_found;
    (* Every convex inductive region already licenses the identity and all
       convex combinations of its field maps. Remove redundant generators
       before unfolding; a stuttering field would otherwise pin F(P) to P. *)
    let identity = varmap_of_assoc (List.map (fun v -> v,([v,!/1],!/0,loc)) params) in
    let redundant target alternatives =
      let weights = List.map (fun sb -> Terms.fresh_num_var (),sb) (identity::alternatives) in
      let weighted coefficient rhs =
        let row = List.map (fun (w,sb) -> w,coefficient sb) weights in
        Eq (expand_w (norm_w ~cmp_v (row,minus_num rhs,loc)),Cst (0,1),loc) in
      let equations = concat_map (fun v ->
          let constant sb = let _,c,_ = VarMap.find v sb in c in
          let entry u sb = let vs,_,_ = VarMap.find v sb in
            try List.assoc u vs with Not_found -> !/0 in
          weighted constant (constant target) :: List.map (fun u ->
              weighted (entry u) (entry u target)) params) params in
      let nonnegative = List.map (fun (w,_) -> Leq (Cst (0,1),Lin (1,1,w),loc)) weights in
      match satisfiable (weighted (fun _ -> !/1) !/1 :: nonnegative @ equations) with
      | Left _ -> false | Right _ -> true in
    let rec extreme kept = function
      | [] -> kept
      | sb::rest -> if redundant sb (List.rev_append kept rest) then extreme kept rest
        else extreme (sb::kept) rest in
    let maps = extreme [] maps in
    let pull rows = unique (concat_map (fun sb -> List.map (subst_w ~cmp_v sb) rows) maps) in
    (* F(P) = guard ∩ pre(P). A verified seed is contained in F(seed).
       Keep exact guards at each prefix. At equal depths try all seeds before
       growing the next level, and charge each generated pullback to the
       existing numerical search budget. *)
    let fuel = ref !GuardBudget.abd_timeout_count in
    let advance rows =
      List.iter (fun _ -> fuel := !fuel - List.length rows;
          if !fuel<0 then raise Not_found) maps;
      pull rows in
    let best = ref (0,[]) in
    let rec search prefix level active tails =
      let wanted = List.length active in
      let enough tail =
        let count = List.length (covered active tail) in
        if count > fst !best then best := count,List.rev_append prefix tail;
        count=wanted in
      if tails<>[] && wanted>0 && not (List.exists enough tails) then
        let active = covered active level in
        if List.length active > fst !best then (
          let tails = map_some (fun tail -> let next = advance tail in
              if List.length tail=List.length next &&
                 List.for_all2 (equal_w ~cmp_v) tail next then None else Some next) tails in
          if tails<>[] then search (List.rev_append level prefix) (advance level) active tails) in
    (* An excluded later use or an unrepresentable large coefficient should
       not hide a scheme already found for an earlier caller. *)
    (try search [] guards states (List.map unique seeds)
     with Not_found -> () | Failure msg when msg = "int_of_big_int" -> ());
    let count,rows = !best in
    if count=0 then None else
    let extra = List.filter (fun row -> not (List.exists (equal_w ~cmp_v row) guards)) (unique rows) in
    let extra = List.map atom extra in
    if replay_cycle ~params ~guard ~fields (guard @ extra) loc then Some extra else None
  with Not_found | Terms.Contradiction _ -> None
     | Failure msg when msg = "int_of_big_int" -> None

(* Each component of a guard is an affine function on the public indices.
   The diagonal entries (and 1 for the constant coordinate) suggest rational
   eigenvalues. Verify the projections so a change of basis or a Jordan block
   can only make this proposal unavailable. *)
let spectral_cycle_guard ~params ~guard ~fields loc =
  let cmp_v = state_cmp_v in
  let zero = [],!/0,loc in
  let same = equal_w ~cmp_v and plus = sum_w ~cmp_v in
  let term v = Lin (1,1,v) in
  try
    let maps = cycle_maps params fields loc in
    let project parts sb =
      let eigenvalues = unique_sorted ~cmp:compare_num (!/1 :: List.map (fun v ->
          let vs,_,_ = VarMap.find v sb in
          try List.assoc v vs with Not_found -> !/0) params) in
      concat_map (fun row ->
          let components = map_some (fun rate ->
              let component = List.fold_left (fun p other ->
                  if rate =/ other then p else mult (!/1 // (rate -/ other))
                    (diff ~cmp_v (subst_w ~cmp_v sb p) (mult other p))) row eigenvalues in
              if zero_p component then None else
              if same (subst_w ~cmp_v sb component) (mult rate component)
              then Some component else raise Not_found) eigenvalues in
          if not (same row (List.fold_left plus zero components)) then raise Not_found;
          components) parts in
    let bounds = ref [] and stability = ref [] in
    let cap row =
      let v = Terms.fresh_num_var () in
      bounds := Leq (expand_w row,term v,loc) :: !bounds;
      [v,!/1],!/0,loc in
    let le a b = Leq (expand_w a,expand_w b,loc) in
    let protect row =
      let components = List.fold_left project [row] maps in
      let images component =
        let slope sb =
          let image = subst_w ~cmp_v sb component in
          let vs,c,_ = component and ws,d,_ = image in
          let rate = match vs with
            | [] -> d // c
            | (v,k)::_ -> (try List.assoc v ws with Not_found -> !/0) // k in
          if not (same image (mult rate component)) then raise Not_found;
          rate in
        let rates = List.map slope maps in
        if List.for_all (fun r -> r =/ !/1) rates then (fun _ _ -> component) else
          let upper = cap component in
          let changes_sign = List.exists (fun r -> r </ !/0) rates in
          let reflected = if changes_sign then cap (mult !/(-1) component) else upper in
          let protect_face face opposite =
            if List.exists (fun r -> r >=/ !/0 && r </ !/1) rates then
              bounds := le zero face :: !bounds;
            if List.exists (fun r -> r >/ !/1) rates then
              stability := le face zero :: !stability;
            List.iter (fun r -> if r </ !/0 then
                stability := le (mult (abs_num r) opposite) face :: !stability)
              (unique_sorted ~cmp:compare_num rates) in
          protect_face upper reflected;
          if changes_sign then protect_face reflected upper;
          let rates = Array.of_list rates in
          fun i j ->
            let r = rates.(i) */ rates.(j) in
            if r </ !/0 then mult (abs_num r) reflected else mult r upper in
      let faces = List.map images components in
      (* Check the first observation at its actual indices. After two fields
         only the products of common eigenvalues matter, in either order. *)
      let rec pairs i = function
        | [] -> []
        | _::rest as maps -> List.mapi (fun j _ ->
            le (List.fold_left (fun sum image -> plus sum (image i (i+j))) zero faces) zero)
            maps @ pairs (i+1) rest in
      List.map (fun sb -> le (subst_w ~cmp_v sb row) zero) maps @ pairs 0 maps in
    let entry = concat_map protect (cycle_rows guard) in
    let future = !stability @ entry in
    let domain = guard @ !bounds @ future in
    (* Check the actual field maps against the complete scheme, keeping its
       private caps fixed through each recursive occurrence. *)
    if replay_cycle ~params ~guard ~fields domain loc then Some (!bounds,future) else None
  with Not_found -> None
     | Failure msg when msg = "int_of_big_int" -> None

(* The closed convex hull of two nonempty polyhedra: write x=y+(x-y)
   and scale their constant terms by t and 1-t. Project one coordinate
   at a time. If an explicit hull becomes large, retain both typings in
   the extended disjunctive form below. *)
let cycle_hull ~params left right loc =
  let cmp_v = state_cmp_v in
  let prune phi =
    let rec take kept = function
      | [] -> List.rev kept
      | row::rest ->
        if implies_cnj (satisfiable_exn (List.rev_append kept rest)) [row] then take kept rest
        else take (row::kept) rest in
    take [] phi in
  let left = cycle_rows (prune left) and right = cycle_rows (prune right) in
  let t = Terms.fresh_num_var () and part = List.map (fun _ -> Terms.fresh_num_var ()) params in
  let pieces = varmap_of_assoc (List.combine params part) in
  let lift first (vs,c,lc) =
    let split = List.map (fun (v,k) -> VarMap.find v pieces, (if first then k else minus_num k)) vs in
    if first then norm_w ~cmp_v ((t,c)::split,!/0,lc)
    else norm_w ~cmp_v ((t,minus_num c)::(split @ vs),c,lc) in
  let needs_scale = List.exists (fun (_,c,_) -> c <>/ !/0) (left @ right) in
  let initial = List.map (lift true) left @ List.map (lift false) right in
  let vars,initial = if needs_scale then
      t::part, ([t,!/(-1)],!/0,loc)::([t,!/1],!/(-1),loc)::initial else part,initial in
  prune (List.map (expand_atom false) (project_cycle_rows vars initial loc))

(* The caps have a feasible choice at every public index. A private slack
   above each branch's violations encodes their union with one minimum.
   The common reference keeps that minimum printable in source syntax. *)
let join_cycle_guards ~params ~fields ~old ~guard ~bounds ~future loc =
  let all = guard @ bounds @ future in
  let state = satisfiable_exn all in
  if implies_cnj state old then None else
  let earlier = satisfiable_exn old in
  let hidden = VarSet.diff (fvs_formula all) (vars_of_list params) in
  let public = match project_exists ~vars:hidden all with [p] -> p | _ -> raise Not_found in
  if implies_cnj earlier public then Some all else
  let hull = try
      let hull = cycle_hull ~params old public loc in
      if implies_cnj earlier hull && implies_cnj state hull && replay_cycle ~params ~guard ~fields hull loc
      then Some hull else None
    with Not_found | Nonlinear_elimination | Terms.Contradiction _ -> None
       | Failure msg when msg = "int_of_big_int" -> None in
  match hull with Some _ -> hull | None ->
  let reference = List.hd params in
  let branch rows =
    let s = Terms.fresh_num_var () in
    let gap = Add [Lin (1,1,s); Lin (-1,1,reference)] in
    let bound a b = Leq (a,Add [b;gap],loc) in
    let atoms = concat_map (function
        | Leq (a,b,_) -> [bound a b]
        | Eq (a,b,_) -> [bound a b; bound b a]
        | _ -> raise Not_found) rows in
    gap,atoms in
  let common,future = List.partition (fun a -> implies_cnj earlier [a]) future in
  let shared = guard @ common in
  let state = satisfiable_exn shared in
  let old = List.filter (fun a -> not (implies_cnj state [a])) old in
  let left,l = branch old and right,r = branch future in
  Some (shared @ bounds @ l @ r @ [Subopti (left,right,loc)])



(* Cyclic-value AST helpers and Proposer plugin layers. *)

let enabled = ref true

let without f =
  let saved = !enabled in
  enabled := false;
  Fun.protect ~finally:(fun () -> enabled := saved) f

let empty_cycle_msg =
  "No index satisfies every unfolding of this recursive constructor value"

(* A direct recursive constructor allocates one node. Each recursive field
   opens that same node at its own indices. Hidden witnesses or other fields
   require a separate construction. *)
let direct_cycle ?(lookup = fun tag -> Hashtbl.find_opt Terms.sigma tag) self =
  let open Terms in
  function
  | Cons (tag, (_ :: _ as args), _loc)
    when tag <> tuple &&
         List.for_all (function Var (x, _) -> x = self | _ -> false) args ->
    (match lookup tag with
     | None -> None
     | Some sch ->
       let _, phi, fields, name, params = Infer.freshen_cns_scheme sch in
       let interface = vars_of_list params in
       if VarSet.cardinal interface <> List.length params ||
          List.length fields <> List.length args ||
          not (List.for_all (fun v -> is_numeric_sort (var_sort v)) params)
       then None
       else
         (try
            let guard = Infer.numeric_admission phi in
            let fields = List.map (function
                | TCons (child, ts) when child = name && List.length ts = List.length params &&
                    List.for_all (fun t -> typ_is_numeric t &&
                                           VarSet.subset (fvs_typ t) interface) ts ->
                  List.map NumLogic.num_of ts
                | _ -> raise Not_found) fields in
            if VarSet.subset (NumDefs.fvs_formula guard) interface
            then Some (name, params, guard, fields) else None
          with Not_found -> None))
  | _ -> None

let written_cycle name params guard fields scheme loc =
  let open Terms in
  let _, phi, result = Infer.freshen_val_scheme scheme in
  match result with
  | TCons (head, args) when head = name && List.length args = List.length params ->
    (try
       let variables = List.map (function
           | TVar v | Alien (Num_term (NumDefs.Lin (1, 1, v)))
             when is_numeric_sort (var_sort v) -> v
           | _ -> raise Not_found) args in
       if VarSet.cardinal (vars_of_list variables) <> List.length params then false else
       let rename = varmap_of_assoc (List.combine variables params) in
       replay_cycle ~params ~guard ~fields
         (Infer.numeric_admission (hvsubst_formula rename phi)) loc
     with Not_found -> false)
  | _ -> false

(* Written result types at later aliases give demands on this binding. Track
   ordinary aliases as long as they still refer to it, including shadowing
   in a nonrecursive right-hand side. These are synthesis hints; the normal
   type checker still checks each use against the single published scheme. *)
let cycle_callers self name params remaining =
  let open Terms in
  let rec remove names = function
    | PVar (v, _) -> Strings.remove v names
    | PAnd (a, b, _) -> remove (remove names a) b
    | PCons (_, ps, _) -> List.fold_left remove names ps
    | Zero | One _ -> names in
  let demand lc scheme =
    let _, phi, result = Infer.freshen_val_scheme scheme in
    match result with
    | TCons (head, ts) when head = name && List.length ts = List.length params &&
        List.for_all typ_is_numeric ts ->
      (try Some (List.map2 (fun v t ->
           NumDefs.Eq (NumDefs.Lin (1, 1, v), NumLogic.num_of t, lc)) params ts @
                 Infer.numeric_admission phi)
       with Not_found -> None)
    | _ -> None in
  let rec scan names acc rest = if Strings.is_empty names then acc else match rest with
    | [] -> acc
    | (_, LetVal (_, PVar (v, _), Var (src, _), written, lc)) :: rest
      when Strings.mem src names ->
      let acc = match written with None -> acc | Some { Terms.scheme = s; _ } ->
          (match demand lc s with None -> acc | Some d -> d :: acc) in
      scan (Strings.add v names) acc rest
    | (_, LetVal (_, pat, _, _, _)) :: rest -> scan (remove names pat) acc rest
    | (_, LetRecVal (_, v, _, _, _, _) | _, PrimVal (_, v, _, _, _)) :: rest ->
      scan (Strings.remove v names) acc rest
    | _ :: rest -> scan names acc rest in
  scan (Strings.singleton self) [] remaining

(* A plain alias can reuse a checked lift verbatim. Eliminating its local
   witnesses again may expand a linear chain into exponentially many rows. *)
let has_folded_domain (_, phi, result) loc =
  let open Terms in
  let public = fvs_typ result in
  not (VarSet.subset (fvs_formula phi) public) &&
  (try is_folded_domain ~params:(VarSet.elements public) (Infer.numeric_admission phi) loc
   with Not_found -> false)

(* Witnesses for a cyclic scheme's hidden indices expressed directly in the
   scheme's own parameters and earlier hidden indices, when the cycle
   certificate already builds the tight opening. *)
let fold_witnesses (vs, phi, ty) ~params ~guard ~fields loc =
  let open Terms in
  preserving_fresh_ids @@ fun () ->
  match ty with
  | TCons (_, ts) when List.length ts = List.length params ->
    (try
       let sparams = List.map (function
           | TVar v | Alien (Num_term (NumDefs.Lin (1, 1, v)))
             when is_numeric_sort (var_sort v) -> v
           | _ -> raise Not_found) ts in
       if VarSet.cardinal (vars_of_list sparams) <> List.length params then None else
       let ren = varmap_of_assoc (List.combine params sparams) in
       let guard = Infer.numeric_admission (hvsubst_formula ren guard) in
       let fields = List.map (function
           | TCons (_, us) -> List.map (fun u -> NumLogic.num_of (hvsubst_typ ren u)) us
           | _ -> raise Not_found) fields in
       match cycle_fold_opening ~params:sparams ~guard ~fields
               (Infer.numeric_admission phi) loc with
       | None -> None
       | Some defs ->
         let param_set = fvs_typ ty and bound = vars_of_list vs in
         let resolve v = if VarSet.mem v bound then WScheme v else raise Not_found in
         Infer.export_defs ~resolve
           ~skip:(fun v -> VarSet.mem v param_set || not (VarSet.mem v bound))
           ~name:(fun v -> v) defs
     with Not_found -> None)
  | _ -> None

(* The identity witness of a scheme's hidden variables at a use whose
   enclosing definition has the same scheme. *)
let identity_witnesses (vs, _, ty) =
  let open Terms in
  preserving_fresh_ids @@ fun () ->
  let hidden = List.filter (fun v -> not (VarSet.mem v (fvs_typ ty))) vs in
  if hidden = [] then None else
  let placeholders, _ = Infer.freshening hidden in
  Some (List.map2 (fun v p -> { wvar = v; wdef = WEq (TVar p) }) hidden placeholders,
        List.map2 (fun v p -> p, WScope v) hidden placeholders)

let covers_cycle_callers name params demands scheme loc =
  let open Terms in
  let vs, phi, result = Infer.freshen_val_scheme scheme in
  match result with
  | TCons (head, ts) when head = name && List.length ts = List.length params &&
      List.for_all typ_is_numeric ts ->
    (try
       let eqs = List.map2 (fun v t ->
           NumDefs.Eq (NumDefs.Lin (1, 1, v), NumLogic.num_of t, loc)) params ts in
       let opening = eqs @ Infer.numeric_admission phi and hidden = vars_of_list vs in
       List.for_all (fun premise ->
           NumLinear.cycle_alias ~budget:!GuardBudget.abd_timeout_count
             ~premise ~hidden opening loc) demands
     with Not_found -> false)
  | _ -> false

(* The returned value must be instantiable at every index of the proposed
   cycle domain. A fresh copy of the inferred variables supplies its witnesses. *)
let covers_cycle (guard, ty) inferred loc =
  let open Terms in
  let vs, actual, result = Infer.freshen_val_scheme inferred in
  match ty, result with
  | TCons (name, params), TCons (other, terms) when name = other &&
      List.length params = List.length terms &&
      List.for_all typ_is_numeric terms ->
    (try
       let equalities = List.map2 (fun p t ->
           NumDefs.Eq (NumLogic.num_of p, NumLogic.num_of t, loc)) params terms in
       NumQuery.common_result_possible ~keys:(fvs_typ ty) ~witnesses:(vars_of_list vs)
         ~admissions:[Infer.numeric_admission guard]
         ~post:(equalities @ Infer.numeric_admission actual) []
     with Not_found | NumLogic.Nonlinear_elimination | Contradiction _ -> false
        | Failure msg when msg = "int_of_big_int" -> false)
  | _ -> false

(* Express the earlier type at the same public tuple before taking the union.
   Each opening has its own witnesses for the earlier quantified variables. *)
let join_cycle_scheme ~name ~params ~fields ~guard ~bounds ~future earlier loc =
  let open Terms in
  let vs, phi, result = Infer.freshen_val_scheme earlier in
  match result with
  | TCons (head, args) when head = name && List.length args = List.length params &&
      List.for_all typ_is_numeric args ->
    (try
       let opened = List.map2 (fun p t ->
           NumDefs.Eq (NumDefs.Lin (1, 1, p), NumLogic.num_of t, loc)) params args in
       match NumLogic.project_exists ~vars:(vars_of_list vs)
               (opened @ Infer.numeric_admission phi) with
       | [old] when NumLogic.implies_cnj (NumLogic.satisfiable_exn old) guard ->
         join_cycle_guards ~params ~fields ~old ~guard ~bounds ~future loc
       | _ -> None
     with Not_found | NumLogic.Nonlinear_elimination | Contradiction _ -> None
        | Failure msg when msg = "int_of_big_int" -> None)
  | _ -> None

let build_cycle_candidate ~reusable docu x tag args lc written loc scheme =
  let open Terms in
  let body = Cons (tag, List.map (function Var (v, l) -> Var (v, l) | _ -> assert false) args, lc) in
  let uses = match scheme with
    | vs, phi, TCons (_, ts) ->
      (try
         let _, cphi, fields, _, params = Infer.freshen_cns_scheme (Hashtbl.find sigma tag) in
         let to_scheme = List.fold_left2 (fun sb v t -> VarMap.add v (t, lc) sb)
             VarMap.empty params ts in
         let fold_w = fold_witnesses scheme ~params ~guard:cphi ~fields lc in
         List.concat (List.map2 (fun arg field -> match arg, field with
             | Var (v, l), TCons (_, us) ->
               let w = match fold_w with
                 | Some _ as w -> w
                 | None ->
                   Infer.opening_witnesses ~premise:phi ~outer:vs scheme
                     (List.map (subst_typ to_scheme) us) l in
               (match w with Some w -> [(v, l), w] | None -> [])
             | _ -> []) args fields)
       with Not_found | Invalid_argument _ -> [])
    | _ -> [] in
  let prov = if written <> None then Written else Inferred in
  Proposer.{
    bindings = [x, scheme];
    items = [ILetRecVal (docu, x, body, scheme, [], { no_choices with uses }, prov, loc)];
    reusable_schemes = if reusable then [scheme] else [];
  }

let nice_cycle_scheme ty domain =
  let open Terms in
  let phi = NumLogic.formula_of_sort domain in
  let vs = VarSet.elements (VarSet.union (fvs_typ ty) (fvs_formula phi)) in
  let sb, (vs, phi) = nice_ans ~fvs:(fvs_typ ty) (vs, phi) in
  vs, phi, hvsubst_typ sb ty

let direct_cycle_match ~expect_written p =
  match Infer.problem_source p with
  | [], Terms.LetRecVal (docu, x, (Terms.Cons (tag, args, lc) as e), written, tests, loc)
    when (written <> None) = expect_written && not (Infer.has_signature_target written) ->
    (match direct_cycle x e with
     | None -> None
     | Some (name, params, guard, fields) ->
       Some (docu, x, tag, args, lc, written, tests, loc, name, params, guard, fields))
  | _ -> None

let program_has_direct_cycle prog =
  let cns = Hashtbl.create 32 in
  let lookup tag = Hashtbl.find_opt cns tag in
  List.exists (function
      | _, Terms.ValConstr (_, name, vs, phi, args, c_n, c_args, _) ->
        Hashtbl.replace cns name (vs, phi, args, c_n, c_args);
        false
      | [], Terms.LetRecVal (_, x, (Terms.Cons _ as e), written, tests, loc)
        when not (Infer.has_signature_target written) ->
        (match direct_cycle ~lookup x e with
         | None -> false
         | Some (name, params, guard, fields) ->
           match written with
           | None -> true
           | Some { Terms.scheme; _ } ->
             tests = [] && written_cycle name params guard fields scheme loc)
      | _ -> false)
    prog

let layers () =
  if not !enabled then []
  else
    let open Proposer in
    let alias_cycle_reuse = {
      switch = Some Strategy.alias_reuse;
      ask = Instead (fun p ->
          match Infer.problem_source p with
          | [], Terms.LetVal (docu, (Terms.PVar (x, _) as pat), Terms.Var (y, lc), None, loc) ->
            (match List.assoc_opt y (Infer.problem_gamma p) with
             | Some old
               when List.memq old (Infer.problem_reusable_cycles p) ||
                    has_folded_domain old loc ->
               Some (fun () ->
                   let fc = Infer.build_alias_candidate
                       ?witness:(identity_witnesses old)
                       docu pat y lc None loc x old in
                   Answer (Infer.direct_answer fc))
             | _ -> None)
          | _ -> None);
    } in
    let written_cycle_strat = {
      switch = Some Strategy.cycle_written;
      ask = Instead (fun p ->
          (* Check [problem_peek_enabled] without marking reached so
             [-disable cycle_written] keeps skipping [written_cycle] replay
             (and [direct_cycle_match]) now that replay runs before [Some],
             and return [None] when [written_cycle] is false so [cycle_written]
             is marked reached only when a written cycle applies. *)
          if not (Infer.problem_peek_enabled p Strategy.cycle_written) then None
          else
            match direct_cycle_match ~expect_written:true p with
            | Some (docu, x, tag, args, lc, Some { Terms.scheme; _ }, [], loc,
                    name, params, guard, fields)
              when written_cycle name params guard fields scheme loc ->
              Some (fun () ->
                  let fc = build_cycle_candidate ~reusable:false
                      docu x tag args lc (Some scheme) loc scheme in
                  if Infer.problem_rigid_without_chi p then
                    Answer (Infer.direct_answer fc)
                  else
                    let (w_vs, _, _) = scheme in
                    let solved =
                      Contract.{ empty_item_solved with
                                 binder_images = List.map (fun v -> v, Terms.TVar v) w_vs } in
                    Answer (Infer.direct_answer ~solved fc))
            | _ -> None);
    } in
    (* One coordinated strategy over inferred direct cycles so [direct_cycle]
       (which freshens the constructor's variables) runs once per item,
       matching the original fresh-ID draw order. *)
    let inferred_cycle_strat = {
      switch = None;
      ask = Instead (fun p ->
          match direct_cycle_match ~expect_written:false p with
          | Some (docu, x, tag, args, lc, None, tests, loc,
                  name, params, guard, fields) ->
            Some (fun () ->
                let ty = Terms.TCons (name, List.map (fun v -> Terms.TVar v) params) in
                let empty () =
                  Refuse (Terms.NoAnswer (Num_sort, empty_cycle_msg, None, lc)) in
                (* Skip disabled guards and count only proposals, including
                   an empty domain that refutes the cycle. *)
                let try_domain s propose =
                  if not (Infer.problem_peek_enabled p s) then Outside_directions
                  else
                    match propose ~params ~guard ~fields loc with
                    | Outside_directions -> Outside_directions
                    | (Empty_cycle | Cycle_guard _) as proposal ->
                      ignore (Infer.problem_enabled p s);
                      proposal in
                let try_optional_domain s propose =
                  if not (Infer.problem_peek_enabled p s) then None
                  else
                    match propose ~params ~guard ~fields loc with
                    | None -> None
                    | Some _ as proposal ->
                      ignore (Infer.problem_enabled p s);
                      proposal in
                match try_domain Strategy.cycle_affine affine_cycle_guard with
                | Empty_cycle -> empty ()
                | Cycle_guard domain ->
                  let contract = NumLogic.formula_of_sort domain, ty in
                  Tentative (Infer.problem_with_contract (Some contract) p, function
                      | Ok cand ->
                        let ans = found_value cand in
                        let ok =
                          Infer.answer_packages ans = [] &&
                          (match Infer.answer_scheme ans with
                           | Some scheme -> covers_cycle contract scheme loc
                           | None -> false) in
                        if ok then Keep cand
                        else
                          Problem (Infer.problem_with_contract None p, function
                              | Ok a -> Keep a
                              | Error e -> Fail e)
                      | Error _ ->
                        Problem (Infer.problem_with_contract None p, function
                            | Ok a -> Keep a
                            | Error e -> Fail e))
                | Outside_directions ->
                  if tests <> [] then Nothing
                  else
                    let exact =
                      match try_optional_domain Strategy.cycle_planar exact_planar_cycle_guard with
                      | Some domain -> Cycle_guard domain
                      | None -> try_domain Strategy.cycle_word word_cycle_guard in
                    match exact with
                    | Empty_cycle -> empty ()
                    | Cycle_guard exact ->
                      let scheme = nice_cycle_scheme ty exact in
                      let fc = build_cycle_candidate ~reusable:true
                          docu x tag args lc None loc scheme in
                      Answer (Infer.direct_answer fc)
                    | Outside_directions ->
                      let spectral =
                        try_optional_domain Strategy.cycle_spectral spectral_cycle_guard in
                      let demands = cycle_callers x name params (Infer.problem_remaining p) in
                      if spectral = None && demands = [] then Nothing
                      else
                        let publish prev_res prev_scheme =
                          let improve ((current, _) as result) = function
                            | None -> result
                            | Some (bounds, future) ->
                              let domain = match current with
                                | None -> Some (guard @ bounds @ future)
                                | Some old ->
                                  join_cycle_scheme ~name ~params ~fields ~guard
                                    ~bounds ~future old loc in
                              match domain with
                              | None -> result
                              | Some domain -> Some (nice_cycle_scheme ty domain), true in
                          let current, changed = improve (prev_scheme, false) spectral in
                          let covered = demands = [] || match current with
                            | None -> false
                            | Some sch -> covers_cycle_callers name params demands sch loc in
                          let caller =
                            if covered then None
                            else
                              match try_optional_domain Strategy.cycle_caller
                                      (caller_cycle_guard ~demands) with
                              | None -> None
                              | Some extra -> Some ([], extra) in
                          let current, changed = improve (current, changed) caller in
                          let covered = covered || match caller, current with
                            | Some _, Some sch -> covers_cycle_callers name params demands sch loc
                            | _ -> false in
                          let folded =
                            if covered then None
                            else try_optional_domain Strategy.cycle_folded
                                (folded_caller_guard ~demands) in
                          let result, reusable = match folded with
                            | None -> (current, changed), false
                            | Some domain ->
                              let proposed = nice_cycle_scheme ty domain in
                              match current with
                              | Some earlier
                                when not (Infer.covers_numeric_alias proposed earlier loc) ->
                                (current, changed), false
                              | _ -> (Some proposed, true), true in
                          match result, prev_res with
                          | (Some s, true), Ok prev_found ->
                            let fc = build_cycle_candidate ~reusable
                                docu x tag args lc None loc s in
                            Answer_or (Infer.direct_answer fc, fun _ -> Keep prev_found)
                          | (Some s, true), Error _ ->
                            let fc = build_cycle_candidate ~reusable
                                docu x tag args lc None loc s in
                            Answer (Infer.direct_answer fc)
                          | _, Ok prev_found -> Keep prev_found
                          | _, Error fail -> Fail fail in
                        Tentative (p, fun prev_res ->
                            match prev_res with
                            | Error _ -> publish prev_res None
                            | Ok prev_found ->
                              (* Force finishing before [publish], matching the
                                 original fresh-ID draw order. *)
                              let fc = Infer.finish_answer (found_value prev_found) in
                              match fc.items with
                              | [Terms.ILetRecVal (_, _, _, old, _, _, _, _)] ->
                                publish prev_res (Some old)
                              | _ -> Keep prev_found))
          | _ -> None);
    } in
    [make_layer [alias_cycle_reuse; written_cycle_strat; inferred_cycle_strat]]
