(** The comparison of an interface's declarations with its program's, on
    declarations that differ in one node or only in names (#1433).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2026
*)
open OUnit
open Defs
open Terms

(* Declarations with every kind of node, at least once each. *)
let program_with_every_node = {|
order Low <= High
lattice Pub <= Sec
datatype Box : type
datatype Pair : type * type
datatype Vec : int
datatype Level : order
datatype Label : lattice
external unit : () → Int = "f"
external arrow : (Int → Bool) → Int → Bool = "f"
external tuple : (Int, Bool, String) → Box (Int, Bool) = "f"
external one : Tuple Bool → Int = "f"
external poly : ∀a, b. a → Pair (a, b) → b = "f"
external index : ∀n, k, x. Integer (n + 2 k) → Vec 3 → Num (1/2 x) → Integer n = "f"
external cond : ∀n, k[0 ≤ n ∧ k = n + 1]. Integer n → Integer k = "f"
external large : ∀i, j, k[k = max (i, j)]. Integer i → Integer j → Integer k = "f"
external small : ∀i, j, k[k = min (i, j)]. Integer i → Integer j → Integer k = "f"
external above : ∀i, j, k[k ≤ max (i, j)]. Integer i → Integer j → Integer k = "f"
external level : ∀o, p[o ≤ p ∧ o ≤ High]. Level o → Level p → Level Low = "f"
external ends : Level ⊥ → Level ⊤ → Label ⊥ → Label ⊤ = "f"
external label : ∀e, f[e ≤ f ∧ e = Pub]. Label e → Label (e ⊔ f) → Label (f ⊓ Sec) = "f"
external typed : ∀a, b[a = Box b]. a → b = "f"
external some : ∀a. a → ∃n[0 ≤ n]. (a, Integer n) = "f"
external two : ∀a. a → ∃n, k[n ≤ k]. (Integer n, Integer k, a) = "f"
external nested : ∀a. Int → ∃b, n. (a, b, ∃c[1 ≤ n]. (b, c, Integer n)) = "f"
external beside : ∀n. Integer n → (∃k[k ≤ n]. Integer k, ∃k[n ≤ k]. Integer k) = "f"
external after : ∀a, b. (∃c. (c, b)) → a → a = "f"
external inside : ∀a, b[a = (∃n, k[n ≤ k]. (Integer n, Integer k, b))]. a → b = "f"
datacons Empty : Vec 0
datacons More : ∀n[0 ≤ n]. Int * Vec n ⟶ Vec (n + 1)
datacons Both : ∀a, b. a * (b, a) * (∃c. (c, a)) ⟶ Pair (a, b)
|}

(* A declaration is its item and the packages in it, the item last. The
   variables of an item are the names that it binds or takes from outside. *)
let parts = function
  | ValConstr (_, _, _, phi, args, _, params, _) -> phi, args, params
  | PrimVal (_, _, (_, phi, ty), _, _) -> phi, [ty], []
  | _ -> assert false

let rec packages_of_typ ty = typ_fold { (typ_make_fold (@) []) with
    fold_exty = fun id _ -> [id] } ty

let rec packages_of_formula phi = List.concat_map (function
    | Eqty (a, b, _) -> packages_of_typ a @ packages_of_typ b
    | _ -> []) phi

let declaration items item =
  let rec packages item =
    let phi, args, _ = parts item in
    List.concat_map (fun id ->
        let package = List.find (function
            | ValConstr (_, Extype i, _, _, _, _, _, _) -> i = id
            | _ -> false) items in
        packages package @ [package])
      (packages_of_formula phi @ List.concat_map packages_of_typ args) in
  packages item @ [item]

(* {2 Changes of one node} *)

let bool = TCons (CNam "Bool", [])

(* Each way to change one element of [xs]. *)
let each change xs =
  List.concat (List.mapi (fun i x ->
      List.map (fun x' -> List.mapi (fun j y -> if i = j then x' else y) xs) (change x)) xs)

let without_one xs = List.mapi (fun i _ -> List.filteri (fun j _ -> i <> j) xs) xs

(* To exchange [a] and [b] in [a → b] is a renaming, unless the rest of the
   declaration tells them apart. It does in [program_with_every_node]. In other
   declarations, only parts that differ in more than names are exchanged. *)
let names_tell_apart = ref true

let differ x y =
  let nameless t =
    let names = VarSet.fold (fun v names ->
        VarMap.add v (VNam (var_sort v, "")) names) (fvs_typ t) VarMap.empty in
    hvsubst_typ names (typ_map { typ_id_map with
        map_exty = fun _ _ -> TCons (CNam "Package", []) } t) in
  if !names_tell_apart then x <> y else nameless x <> nameless y

let swapped as_typ xs = match xs with
  | x :: y :: rest when differ (as_typ x) (as_typ y) -> [y :: x :: rest]
  | _ -> []
let num t = Alien (Num_term t)
let sides make a b change =
  List.map (fun a -> make a b) (change a) @ List.map (make a) (change b)

(* [relink v] gives the variables that can stand for one occurrence of [v] and
   change what it refers to. *)
let rec num_changes relink t = match t with
  | NumDefs.Cst (i, j) -> [NumDefs.Cst (i + 1, j); NumDefs.Add [t; Cst (1, 1)]]
  | Lin (i, j, v) ->
    NumDefs.Lin (i + 1, j, v) :: Add [t; Cst (0, 1)] :: Add [t]
    :: List.map (fun w -> NumDefs.Lin (i, j, w)) (relink v)
  | Add ts ->
    let constant = function NumDefs.Cst _ -> true | _ -> false in
    NumDefs.Mul ts
    :: List.map (fun ts -> NumDefs.Add ts)
      (each (num_changes relink) ts @ without_one ts
       (* The writer puts a constant last, and that form is accepted too. *)
       @ if List.exists constant ts then [] else swapped num ts)
  | Mul ts ->
    NumDefs.Add ts
    :: List.map (fun ts -> NumDefs.Mul ts)
      (each (num_changes relink) ts @ without_one ts @ swapped num ts)

let order_changes relink t =
  List.filter (( <> ) t) OrderDefs.[Bot; Top; Const "Low"; Const "High"]
  @ match t with
  | OrderDefs.OVar v -> List.map (fun w -> OrderDefs.OVar w) (relink v)
  | _ -> []

let rec lattice_changes relink t =
  List.filter (( <> ) t) LatticeDefs.[Bot; Top; Const "Pub"; Const "Sec"]
  @ LatticeDefs.Join (t, t) ::
  match t with
  | LatticeDefs.LVar v -> List.map (fun w -> LatticeDefs.LVar w) (relink v)
  | Join (a, b) ->
    LatticeDefs.Meet (a, b) :: Join (b, a)
    :: sides (fun a b -> LatticeDefs.Join (a, b)) a b (lattice_changes relink)
  | Meet (a, b) ->
    LatticeDefs.Join (a, b) :: Meet (b, a)
    :: sides (fun a b -> LatticeDefs.Meet (a, b)) a b (lattice_changes relink)
  | _ -> []

let rec typ_changes relink ty =
  TCons (tuple, [ty]) :: Fun (ty, bool) ::
  match ty with
  | TVar v -> bool :: List.map (fun w -> TVar w) (relink v)
  | Fun (a, b) ->
    TCons (tuple, [a; b]) :: List.map (function [a; b] -> Fun (a, b) | _ -> assert false)
      (swapped Fun.id [a; b])
    @ sides (fun a b -> Fun (a, b)) a b (typ_changes relink)
  (* [declaration] gives the content of a package as an item of its own. *)
  | TCons ((Extype _ | Record _), _) -> [bool]
  | TCons (CNam c, args) ->
    TCons (CNam (c ^ "'"), args)
    :: List.map (fun args -> TCons (CNam c, args))
      ((args @ [bool]) :: without_one args @ swapped Fun.id args @ each (typ_changes relink) args)
  | Alien (Num_term t) -> List.map (fun t -> Alien (Num_term t)) (num_changes relink t)
  | Alien (Order_term t) -> List.map (fun t -> Alien (Order_term t)) (order_changes relink t)
  | Alien (Lattice_term t) ->
    List.map (fun t -> Alien (Lattice_term t)) (lattice_changes relink t)

let atom_changes relink atom =
  let turned as_typ make a b = if differ (as_typ a) (as_typ b) then [make b a] else [] in
  CFalse dummy_loc ::
  match atom with
  (* The writer can turn an equation of types round, and so give another one of
     the forms that are accepted. *)
  | Eqty (a, b, loc) -> sides (fun a b -> Eqty (a, b, loc)) a b (typ_changes relink)
  | A (Num_atom atom) ->
    let open NumDefs in
    let change make other a b =
      other :: turned num make a b @ sides make a b (num_changes relink) in
    List.map (fun a -> A (Num_atom a)) (match atom with
        | Eq (a, b, l) -> change (fun a b -> Eq (a, b, l)) (Leq (a, b, l)) a b
        | Leq (a, b, l) -> change (fun a b -> Leq (a, b, l)) (Eq (a, b, l)) a b
        | Opti (a, b, l) -> change (fun a b -> Opti (a, b, l)) (Subopti (a, b, l)) a b
        | Subopti (a, b, l) -> change (fun a b -> Subopti (a, b, l)) (Opti (a, b, l)) a b)
  | A (Order_atom atom) ->
    let open OrderDefs in
    let change make other a b =
      other :: turned (fun t -> Alien (Order_term t)) make a b
      @ sides make a b (order_changes relink) in
    List.map (fun a -> A (Order_atom a)) (match atom with
        | Eq (a, b, l) -> change (fun a b -> Eq (a, b, l)) (Leq (a, b, l)) a b
        | Leq (a, b, l) -> change (fun a b -> Leq (a, b, l)) (Eq (a, b, l)) a b)
  | A (Lattice_atom atom) ->
    let open LatticeDefs in
    let change make other a b =
      other :: turned (fun t -> Alien (Lattice_term t)) make a b
      @ sides make a b (lattice_changes relink) in
    List.map (fun a -> A (Lattice_atom a)) (match atom with
        | Eq (a, b, l) -> change (fun a b -> Eq (a, b, l)) (Leq (a, b, l)) a b
        | Leq (a, b, l) -> change (fun a b -> Leq (a, b, l)) (Eq (a, b, l)) a b)
  | _ -> []

(* The kind of a condition, as the name of a type, and its sides. *)
let typs_of_atom atom =
  let make kind side a b = [TCons (CNam kind, []); side a; side b] in
  let order t = Alien (Order_term t) and lattice t = Alien (Lattice_term t) in
  match atom with
  | Eqty (a, b, _) -> make "Eqty" Fun.id a b
  | A (Num_atom (NumDefs.Eq (a, b, _))) -> make "=" num a b
  | A (Num_atom (NumDefs.Leq (a, b, _))) -> make "≤" num a b
  | A (Num_atom (NumDefs.Opti (a, b, _))) -> make "opti" num a b
  | A (Num_atom (NumDefs.Subopti (a, b, _))) -> make "subopti" num a b
  | A (Order_atom (OrderDefs.Eq (a, b, _))) -> make "=" order a b
  | A (Order_atom (OrderDefs.Leq (a, b, _))) -> make "≤" order a b
  | A (Lattice_atom (LatticeDefs.Eq (a, b, _))) -> make "=" lattice a b
  | A (Lattice_atom (LatticeDefs.Leq (a, b, _))) -> make "≤" lattice a b
  | _ -> []

let other_sort v = match var_sort v with
  | Type_sort -> Int_sort
  | Int_sort -> Num_sort
  | Num_sort -> Int_sort
  | Order_sort -> Lattice_sort
  | Lattice_sort -> Order_sort

let item_changes item =
  let phi, args, params = parts item in
  let vars = VarSet.union (fvs_formula phi) (VarSet.union (fvs_typs args) (vars_of_list params)) in
  let own = match item with
    | ValConstr (_, Extype _, vs, _, _, _, _, _) ->
      VarSet.diff (vars_of_list vs) (vars_of_list params)
    | _ -> VarSet.empty in
  (* How many parts of the item mention a variable, at least. *)
  let mentions v =
    let leaves ty = typ_fold { (typ_make_fold (+) 0) with
        fold_tvar = (fun w -> if v = w then 1 else 0);
        fold_exty = (fun _ _ -> 0);
        fold_alien = (fun t -> if VarSet.mem v (fvs_typ (Alien t)) then 1 else 0) } ty in
    List.fold_left (+) 0
      (List.map (fun a -> if VarSet.mem v (fvs_formula [a]) then 1 else 0) phi
       @ List.map leaves args
       @ match item with
       | ValConstr (_, (CNam _ | Record _), _, _, _, _, _, _) when List.mem v params -> [1]
       | _ -> []) in
  (* A new name for the only occurrence of a variable of the whole type would be
     a renaming. *)
  let relink v =
    List.filter (fun w -> w <> v && var_sort w = var_sort v) (VarSet.elements vars)
    @ (if VarSet.mem v own || mentions v > 1 then [next_var vars (var_sort v)] else []) in
  let make phi args params = match item with
    | ValConstr (doc, tag, vs, _, _, cn, _, loc) ->
      ValConstr (doc, tag, vs, phi, args, cn, params, loc)
    | PrimVal (doc, x, (vs, _, _), ext, loc) ->
      PrimVal (doc, x, (vs, phi, List.hd args), ext, loc)
    | item -> item in
  let bare = List.map (replace_loc_atom dummy_loc) phi in
  let repeats = List.length (List.sort_uniq compare bare) < List.length bare in
  List.map (fun phi -> make phi args params)
    ((* The writer drops a condition that is repeated. *)
      (if repeats then [] else without_one phi @ List.map (fun a -> phi @ [a]) phi)
      @ (match phi with
          | a :: b :: rest when differ (TCons (tuple, typs_of_atom a))
                (TCons (tuple, typs_of_atom b)) -> [b :: a :: rest]
          | _ -> [])
      @ each (atom_changes relink) phi)
  @ List.map (fun args -> make phi args params) (each (typ_changes relink) args)
  @ (match item with
      | ValConstr (_, (CNam _ | Record _), _, _, _, _, _, _) ->
        List.map (fun args -> make phi args params)
          ((args @ [bool]) :: without_one args @ swapped Fun.id args)
        @ List.map (make phi args)
          (swapped (fun v -> TVar v) params @ without_one params)
      (* A package without one of its variables, which is then free. *)
      | ValConstr (_, Extype _, _, _, _, _, _, _) ->
        List.map (fun v -> make phi args (v :: params)) (VarSet.elements own)
      | _ -> [])
  (* A variable of another sort, throughout the item. The arguments of a package
     only repeat its free variables, so they are no use of a variable. *)
  @ List.map (fun v ->
      let names = VarMap.singleton v (next_var vars (other_sort v)) in
      let rename v = Option.value (VarMap.find_opt v names) ~default:v in
      let item = make (hvsubst_formula names phi) (List.map (hvsubst_typ names) args)
          (List.map rename params) in
      match item with
      | ValConstr (doc, tag, vs, phi, args, cn, params, loc) ->
        ValConstr (doc, tag, List.map rename vs, phi, args, cn, params, loc)
      | item -> item)
    (List.filter (fun v -> mentions v > 0) (VarSet.elements vars))

(* {2 Renaming} *)

(* Every variable gets another name of its sort. Half of the time, a variable of a
   package hides one from outside that the package does not mention. *)
let renamed state declaration =
  let renamed = ref [] in
  let package id = List.find (function
      | ValConstr (_, Extype i, _, _, _, _, _, _) -> i = id
      | _ -> false) declaration in
  let bind ~outside names own =
    VarSet.fold (fun v names ->
        let taken = VarMap.fold (fun _ w taken -> var_str w :: taken) names [] in
        let letters = var_letters (var_sort v) in
        let hidden = VarMap.fold (fun _ w hidden ->
            if var_sort w = var_sort v && not (List.mem (var_str w) taken)
            then w :: hidden else hidden) outside [] in
        let rec pick n =
          let name = String.make 1 letters.[Random.State.int state (String.length letters)]
                     ^ if n < 5 then "" else string_of_int n in
          if List.mem name taken then pick (n + 1) else VNam (var_sort v, name) in
        let name = match hidden with
          | w :: _ when Random.State.bool state -> w
          | _ -> pick 0 in
        VarMap.add v name names) own names in
  let rec rename outside item =
    let phi, args, params = parts item in
    let own = VarSet.diff
        (VarSet.union (fvs_formula phi) (VarSet.union (fvs_typs args) (vars_of_list params)))
        (match item with
         | ValConstr (_, Extype _, _, _, _, _, _, _) -> vars_of_list params
         | _ -> VarSet.empty) in
    let names =
      bind ~outside (VarMap.filter (fun v _ -> List.mem v params) outside) own in
    List.iter (fun id -> rename names (package id))
      (packages_of_formula phi @ List.concat_map packages_of_typ args);
    let rename v = Option.value (VarMap.find_opt v names) ~default:v in
    let phi = hvsubst_formula names phi and args = List.map (hvsubst_typ names) args in
    renamed := (match item with
        | ValConstr (doc, tag, vs, _, _, cn, params, loc) ->
          ValConstr (doc, tag, List.map rename vs, phi, args, cn, List.map rename params, loc)
        | PrimVal (doc, x, (vs, _, _), ext, loc) ->
          PrimVal (doc, x, (List.map rename vs, phi, List.hd args), ext, loc)
        | item -> item) :: !renamed in
  rename VarMap.empty (List.nth declaration (List.length declaration - 1));
  List.rev !renamed

(* {2 The test} *)

let refused ~declarations ~source program declaration =
  let values = List.filter_map (function
      | PrimVal (ve_doc, ve_name, ve_scheme, _, ve_loc) ->
        Some Interface.{ ve_doc; ve_name; ve_kind = Sig_external; ve_scheme; ve_loc;
                         ve_extypes = [] }
      | _ -> None) declaration in
  Interface.disagreements ~declarations ~source
    ~program_file:"program" ~program { file = Some "interface"; items = declaration; values }
  <> []

let show declaration =
  String.concat "\n" (List.map (fun item ->
      let phi, args, _ = parts item in
      Holes.one_line pr_formula phi ^ " | "
      ^ String.concat " * " (List.map (Holes.one_line pr_ty) args)) declaration)

let tests = "Interface" >::: [
  "#1433: a declaration with one changed node is refused, and a renamed one is accepted" >::
  (fun () ->
     Fun.protect ~finally:(fun () -> names_tell_apart := true; reset_state ()) @@ fun () ->
     let state = Random.State.make [| 1433 |] in
     let changes = ref 0 and count = ref 0 in
     let check ~declarations source =
       let refused = refused ~declarations ~source in
       reset_state ();
       current_file_name := "program";
       let program = InvarGenT.parse (Lexing.from_string source) in
       List.iter (fun item ->
           match item with
           | PrimVal _ | ValConstr (_, (CNam _ | Record _), _, _, _, _, _, _) ->
             let declaration = declaration program item in
             incr count;
             assert_bool ("refused itself:\n" ^ show declaration)
               (not (refused program declaration));
             for _ = 1 to 3 do
               let renamed = renamed state declaration in
               assert_bool ("refused:\n" ^ show declaration ^ "\nrenamed to:\n" ^ show renamed)
                 (not (refused program renamed))
             done;
             List.iter (fun changed ->
                 incr changes;
                 assert_bool ("accepted:\n" ^ show declaration ^ "\nchanged to:\n" ^ show changed)
                   (refused program changed))
               (each item_changes declaration)
           | _ -> ()) program in
     check ~declarations:InvarGenT.written_declarations program_with_every_node;
     names_tell_apart := false;
     Sys.readdir (Filename.dirname (InvarGenTTest.example_path "pointwise_head"))
     |> Array.to_list
     |> List.filter (fun file -> Filename.check_suffix file ".gadti.target")
     |> List.sort compare
     |> List.iter (fun file ->
         let path = InvarGenTTest.example_path (Filename.chop_suffix file ".gadti.target") in
         (* The writer solves the conditions of a constructor, and can give one of
            the changed forms. Here only the program's own form counts. *)
         check ~declarations:(fun _ -> []) (InvarGenTTest.input_file (path ^ ".gadt")));
     let enough = Printf.sprintf "%d declarations, %d changes" !count !changes in
     assert_bool enough (!count > 2000 && !changes > 50_000))]
