(** SMT-LIB 2 printing of InvarGenT formulas, and an incremental SMT
    solver running as a separate process on a pipe.

    The type sort is one algebraic datatype [Ty] with a constructor per
    type constructor and arity in use, the numeric sort is [Real], the
    order sort is a finite enumeration datatype [Ord] of the program's
    declared elements plus [O_Bot] and [O_Top], and the lattice sort is
    a bitvector sort [Lat] encoding the declared principal up-sets and
    one symbolic up-set coordinate.

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. (C) Lukasz Stafiniak 2026
*)
open Defs
open Terms

(** {2 Symbols} *)

(* Quoted symbols admit most characters. Escaping everything outside
   [A-Za-z0-9_] keeps them portable across solvers. *)
let escape name =
  let b = Buffer.create (String.length name) in
  String.iter (fun c -> match c with
      | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' -> Buffer.add_char b c
      | c -> Buffer.add_string b (Printf.sprintf "~%02X" (Char.code c)))
    name;
  Buffer.contents b

let sort_tag = function
  | Type_sort -> "t"
  | Int_sort -> "i"
  | Num_sort -> "n"
  | Order_sort -> "o"
  | Lattice_sort -> "l"

let var_sym = function
  | VNam (s, n) -> "|" ^ sort_tag s ^ "_" ^ escape n ^ "|"
  | VId (s, i) -> "|" ^ sort_tag s ^ "#" ^ string_of_int i ^ "|"

(** Integer mode: the numeric sort is [Int]. Every linear atom is scaled to
    integer coefficients. The Horn export uses it for solvers whose rational arithmetic is
    missing or unreliable; the checker never sets it. *)
let int_mode = ref false

let smt_sort = function
  | Type_sort -> "Ty"
  | Int_sort -> "Int"
  | Num_sort -> if !int_mode then "Int" else "Real"
  | Order_sort -> "Ord"
  | Lattice_sort -> "Lat"

let cns_sym name arity =
  match name with
  | Extype i -> "|Ex" ^ string_of_int i ^ "/" ^ string_of_int arity ^ "|"
  | CNam n -> "|T_" ^ escape n ^ "/" ^ string_of_int arity ^ "|"
  | Record _ -> assert false

(** {2 Terms and atoms} *)

(* Signs are handled on the digits: negating [min_int] would overflow. *)
let rat j k =
  let digits n =
    let s = string_of_int n in
    if n < 0 then String.sub s 1 (String.length s - 1) else s in
  let negative = (j < 0) <> (k < 0) && j <> 0 in
  let point = if !int_mode then "" else ".0" in
  let num = digits j ^ point and den = digits k ^ point in
  let mag = if digits k = "1" then num else "(/ " ^ num ^ " " ^ den ^ ")" in
  if negative then "(- " ^ mag ^ ")" else mag

let numeric_var v =
  if var_sort v = Int_sort && not !int_mode then "(to_real " ^ var_sym v ^ ")"
  else var_sym v

let rec structural_term ~zero ~one ~cst ~lin = function
  | NumDefs.Cst (j, k) -> cst j k
  | NumDefs.Lin (j, k, v) -> lin j k v
  | NumDefs.Add [] -> zero
  | NumDefs.Add [t] -> structural_term ~zero ~one ~cst ~lin t
  | NumDefs.Add ts ->
    "(+ " ^ String.concat " " (List.map (structural_term ~zero ~one ~cst ~lin) ts) ^ ")"
  | NumDefs.Mul [] -> one
  | NumDefs.Mul [t] -> structural_term ~zero ~one ~cst ~lin t
  | NumDefs.Mul ts ->
    "(* " ^ String.concat " " (List.map (structural_term ~zero ~one ~cst ~lin) ts) ^ ")"

let num_term t =
  structural_term ~zero:(rat 0 1) ~one:(rat 1 1) ~cst:rat
    ~lin:(fun j k v ->
        if j = k then numeric_var v else "(* " ^ rat j k ^ " " ^ numeric_var v ^ ")")
    t

let ord_const_sym name = "|OC_" ^ escape name ^ "|"

let ord_term = function
  | OrderDefs.Bot -> "O_Bot"
  | OrderDefs.Top -> "O_Top"
  | OrderDefs.Const s -> ord_const_sym s
  | OrderDefs.OVar v -> var_sym v

(** In Horn export mode, declared lattice constants print as
    [(|LC_fn_<name>| |LC_cex_<name>|)] so each clause can universally
    quantify its symbolic counterexample coordinate. *)
let horn_lattice_mode = ref false

let with_horn_lattice k =
  let saved = !horn_lattice_mode in
  horn_lattice_mode := true;
  Fun.protect ~finally:(fun () -> horn_lattice_mode := saved) k

(** When exporting Horn clauses across multiple incremental [lattice]
    declarations, an earlier clause with [k_clause < k_max] generators
    masks out the fixed bits of later generators via [lleq_k<k_clause>]
    and [leq_k<k_clause>]. *)
let horn_lattice_scope : int option ref = ref None

let with_horn_lattice_scope ~k_clause ~k_max k =
  let saved = !horn_lattice_scope in
  horn_lattice_scope :=
    if !horn_lattice_mode && k_clause < k_max then Some k_clause else None;
  Fun.protect ~finally:(fun () -> horn_lattice_scope := saved) k

let contains s sub =
  let n = String.length s and m = String.length sub in
  let rec at i = i + m <= n && (String.sub s i m = sub || at (i + 1)) in
  at 0

let lat_const_prefix = "|LC_"
let lat_const_sym name = lat_const_prefix ^ escape name ^ "|"
let lat_fn_sym name = lat_const_prefix ^ "fn_" ^ escape name ^ "|"
let lat_cex_sym name = lat_const_prefix ^ "cex_" ^ escape name ^ "|"
let lat_leq_sym k = "lleq_k" ^ string_of_int k
let lat_eq_sym k = "leq_k" ^ string_of_int k

(** Whether SMT-LIB text printed by [Smt] names a declared lattice constant,
    under either checker ([|LC_<c>|]) or Horn ([(|LC_fn_<c>| |LC_cex_<c>|)])
    printing. Every lattice-constant symbol begins with [|LC_]. Variables,
    constructors, order constants, and Horn predicates use other prefixes,
    and [escape] encodes [|]. *)
let mentions_lattice_constant text = contains text lat_const_prefix

let rec lat_term = function
  | LatticeDefs.Bot -> "L_Bot"
  | LatticeDefs.Top -> "L_Top"
  | LatticeDefs.Const s ->
    if !horn_lattice_mode then "(" ^ lat_fn_sym s ^ " " ^ lat_cex_sym s ^ ")"
    else lat_const_sym s
  | LatticeDefs.LVar v -> var_sym v
  | LatticeDefs.Join (a, b) -> "(ljoin " ^ lat_term a ^ " " ^ lat_term b ^ ")"
  | LatticeDefs.Meet (a, b) -> "(lmeet " ^ lat_term a ^ " " ^ lat_term b ^ ")"

let lattice_cex_binders lattice =
  List.map (fun name -> "(" ^ lat_cex_sym name ^ " Bool)")
    (LatticeDefs.poset_elements lattice)

let lattice_cex_axioms lattice =
  let elements = Array.of_list (LatticeDefs.poset_elements lattice) in
  let k = Array.length elements in
  let acc = ref [] in
  for i = 1 to k do
    for j = 1 to k do
      if i <> j && LatticeDefs.poset_leq_id lattice i j then
        acc := ("(=> " ^ lat_cex_sym elements.(i - 1) ^ " "
                ^ lat_cex_sym elements.(j - 1) ^ ")") :: !acc
    done
  done;
  List.rev !acc

exception Unprintable of atom

(* In integer mode, terms that are compared get integer coefficients: all
   are multiplied by the least common multiple of their denominators. The
   arithmetic is exact: a coefficient that fits an OCaml int can overflow
   once multiplied. *)
let q j k = Num.(num_of_int j // num_of_int k)

let coefficients t =
  let mons, cst = NumDefs.poly_of_term t in
  cst :: List.map snd (NumDefs.MonMap.bindings mons)

(** The least positive integer that makes every coefficient of [ts] an
    integer. *)
let multiplier ts =
  let open Num in
  List.fold_left (fun m c ->
      let d = num_of_big_int (Ratio.denominator_ratio
                                (Ratio.normalize_ratio (ratio_of_num c))) in
      let g = num_of_big_int (Big_int.gcd_big_int (big_int_of_num m) (big_int_of_num d)) in
      m */ d // g)
    (num_of_int 1) (List.concat_map coefficients ts)

let integral t = NumDefs.integer_summands t || Num.(multiplier [t] =/ num_of_int 1)

(* An integer, in SMT-LIB. *)
let int_lit x =
  let s = Num.string_of_num (Num.abs_num x) in
  if Num.sign_num x < 0 then "(- " ^ s ^ ")" else s

(* Structural [Int] term for inputs certified by [NumDefs.integer_summands],
   keeping products factored instead of expanding through [poly_of_term]. *)
let struct_int_term t =
  structural_term ~zero:"0" ~one:"1"
    ~cst:(fun j k ->
        if k = 1 then int_lit (Num.num_of_int j) else assert false)
    ~lin:(fun j k v ->
        if k <> 1 then assert false
        else if j = 0 then "0"
        else if j = 1 then var_sym v
        else "(* " ^ int_lit (Num.num_of_int j) ^ " " ^ var_sym v ^ ")")
    t

(* The polynomial multiplied by [m], whose coefficients are then integers. *)
let scaled_poly m (mons, cst) =
  let mon_term vs c =
    let vars = List.map var_sym vs in
    let factors =
      if Num.(c =/ num_of_int 1) then vars
      else int_lit c :: vars in
    match factors with
    | [] -> "1"
    | [x] -> x
    | xs -> "(* " ^ String.concat " " xs ^ ")" in
  let parts =
    NumDefs.MonMap.fold (fun vs c acc ->
        mon_term vs Num.(m */ c) :: acc)
      mons
      (let c = Num.(m */ cst) in
       if Num.sign_num c = 0 then [] else [int_lit c]) in
  match parts with
  | [] -> "0"
  | [x] -> x
  | xs -> "(+ " ^ String.concat " " (List.rev xs) ^ ")"

(* The term multiplied by [m], whose coefficients are then integers. *)
let scaled_term m t = scaled_poly m (NumDefs.poly_of_term t)

(* Terms compared with each other: scaled together in integer mode. *)
let integer_vars t =
  VarSet.for_all (fun v -> var_sort v = Int_sort) (NumDefs.fvs_term t)

let structural_int_comparison ts =
  List.for_all NumDefs.integer_summands ts && List.exists NumDefs.has_mul ts

let compared ts =
  if !int_mode || List.for_all integer_vars ts then
    if structural_int_comparison ts then
      List.map struct_int_term ts
    else
      let m = multiplier ts in
      List.map (scaled_term m) ts
  else List.map num_term ts

let num_atom = function
  | NumDefs.Eq (a, b, _) ->
    (match compared [a; b] with
     | [a; b] -> "(= " ^ a ^ " " ^ b ^ ")"
     | _ -> assert false)
  | NumDefs.Leq (a, b, _) ->
    (match compared [a; b] with
     | [a; b] -> "(<= " ^ a ^ " " ^ b ^ ")"
     | _ -> assert false)
  (* [Opti (a, b)] states max (a, b) = 0. Scaling each side by a positive
     factor keeps the sign. *)
  | NumDefs.Opti (a, b, _) ->
    let a = List.hd (compared [a]) and b = List.hd (compared [b]) and z = "0" in
    "(and (<= " ^ a ^ " " ^ z ^ ") (<= " ^ b ^ " " ^ z ^ ") (or (= " ^ a
    ^ " " ^ z ^ ") (= " ^ b ^ " " ^ z ^ ")))"
  (* [Subopti (a, b)] states min (a, b) <= 0. *)
  | NumDefs.Subopti (a, b, _) ->
    let z = "0" in
    "(or (<= " ^ List.hd (compared [a]) ^ " " ^ z ^ ") (<= "
    ^ List.hd (compared [b]) ^ " " ^ z ^ "))"

let ord_atom = function
  | OrderDefs.Eq (a, b, _) -> "(= " ^ ord_term a ^ " " ^ ord_term b ^ ")"
  | OrderDefs.Leq (a, b, _) -> "(oleq " ^ ord_term a ^ " " ^ ord_term b ^ ")"

let lat_atom = function
  | LatticeDefs.Eq (a, b, _) ->
    (match !horn_lattice_scope with
     | Some k -> "(" ^ lat_eq_sym k ^ " " ^ lat_term a ^ " " ^ lat_term b ^ ")"
     | None -> "(= " ^ lat_term a ^ " " ^ lat_term b ^ ")")
  | LatticeDefs.Leq (a, b, _) ->
    (match !horn_lattice_scope with
     | Some k -> "(" ^ lat_leq_sym k ^ " " ^ lat_term a ^ " " ^ lat_term b ^ ")"
     | None -> "(lleq " ^ lat_term a ^ " " ^ lat_term b ^ ")")

(* The graph of a real-valued package witness. Its arguments are numeric
   types so the checker's ordinary formula substitution also reaches them. *)
let conditional_key_pred = -2

let conditional_key_atom v a b yes no loc =
  PredVarU (conditional_key_pred,
            TCons (tuple, List.map (fun t -> Alien (Num_term t)) [v; a; b; yes; no]), loc)

(** The Horn export replaces an inferred constraint by an uninterpreted
    predicate applied to the index variables it constrains. The atom is
    [PredVarU (id, TCons (tuple, args), loc)] with [id >= 0]; the arguments
    are a tuple so that substitution reaches them. Predicate names must
    avoid [T_], [Ex], [OC_], and [LC_], which identify datatype symbols
    and lattice constants in the SMT text. *)
let predicates : (int, string * sort list) Hashtbl.t = Hashtbl.create 16

let pred_name id =
  match Hashtbl.find_opt predicates id with
  | Some (name, _) -> escape name
  | None -> "P" ^ string_of_int id

let pred_sym id = "|" ^ pred_name id ^ "|"

let pred_atom id args loc = PredVarU (id, TCons (tuple, args), loc)

let is_pred_atom = function
  | PredVarU (id, TCons (c, _), _) -> id >= 0 && c = tuple
  | _ -> false

(** Second-order atoms other than predicate applications ([PredVarB],
    [NotEx], [RetType]) have no first-order reading and raise
    [Unprintable]. *)
let num_of_typ = Terms.num_term_of

let fields = ref (fun (_ : cns_name) (_ : int) -> None)

let with_types ctors k =
  let saved = !fields in
  let table = Hashtbl.create 32 in
  List.iter (fun (name, sorts) -> Hashtbl.replace table (name, List.length sorts) sorts) ctors;
  fields := (fun name arity -> Hashtbl.find_opt table (name, arity));
  Fun.protect ~finally:(fun () -> fields := saved) k

let integer_term t =
  if NumDefs.integer_summands t && NumDefs.has_mul t then struct_int_term t
  else
    let poly = NumDefs.poly_of_term t in
    if not (NumDefs.integer_poly poly) then
      raise (Report_toplevel ("Checker: a non-integer term occupies an integer field", None));
    scaled_poly (Num.num_of_int 1) poly

let rec typ t = at_sort (typ_sort t) t
and at_sort expected t =
  match num_of_typ t with
  | Some n when expected = Int_sort -> integer_term n
  | Some n -> num_term n
  | None ->
    match t with
    | TVar v -> var_sym v
    | Fun (a, b) -> "(Fun " ^ typ a ^ " " ^ typ b ^ ")"
    | TCons (c, []) -> cns_sym c 0
    | TCons (c, args) ->
      let sorts = match !fields c (List.length args) with
        | Some sorts -> sorts
        | None -> List.map typ_sort args in
      "(" ^ cns_sym c (List.length args) ^ " "
      ^ String.concat " " (List.map2 at_sort sorts args) ^ ")"
    | Alien (Order_term n) -> ord_term n
    | Alien (Lattice_term n) -> lat_term n
    | Alien (Num_term _) -> assert false

let atom = function
  | PredVarU (id, TCons (c, [v; a; b; yes; no]), _)
    when id = conditional_key_pred && c = tuple && not !int_mode ->
    "(= " ^ typ v ^ " (ite (< " ^ at_sort Num_sort a ^ " " ^ at_sort Num_sort b ^ ") "
    ^ at_sort (typ_sort v) yes ^ " " ^ at_sort (typ_sort v) no ^ "))"
  | PredVarU (id, TCons (c, []), _) when id >= 0 && c = tuple -> pred_sym id
  | PredVarU (id, TCons (c, args), _) when id >= 0 && c = tuple ->
    let sorts = match Hashtbl.find_opt predicates id with
      | Some (_, sorts) -> sorts
      | None -> List.map typ_sort args in
    "(" ^ pred_sym id ^ " " ^ String.concat " " (List.map2 at_sort sorts args) ^ ")"
  | Eqty (a, b, loc) ->
    (match num_of_typ a, num_of_typ b with
     | Some a, Some b -> num_atom (NumDefs.Eq (a, b, loc))
     | _ ->
       if typ_is_lattice a && typ_is_lattice b then
         match !horn_lattice_scope with
         | Some k -> "(" ^ lat_eq_sym k ^ " " ^ typ a ^ " " ^ typ b ^ ")"
         | None -> "(= " ^ typ a ^ " " ^ typ b ^ ")"
       else "(= " ^ typ a ^ " " ^ typ b ^ ")")
  | CFalse _ -> "false"
  | A (Num_atom a) -> num_atom a
  | A (Order_atom a) -> ord_atom a
  | A (Lattice_atom a) -> lat_atom a
  | (PredVarU _ | PredVarB _ | NotEx _ | RetType _) as a -> raise (Unprintable a)

let conj = function
  | [] -> "true"
  | [a] -> a
  | l -> "(and " ^ String.concat " " l ^ ")"

let formula phi = conj (List.map atom phi)

(** Every [Ord] constructor denotes a valid element of the declared poset,
    so no sort validity guard is required. *)
let valid_var _ = None

let binders vs =
  "(" ^ String.concat " "
    (List.map (fun v -> "(" ^ var_sym v ^ " " ^ smt_sort (var_sort v) ^ ")") vs)
  ^ ")"

let forall vs body =
  if vs = [] then body else
  let guards = List.filter_map valid_var vs in
  let body = if guards = [] then body else "(=> " ^ conj guards ^ " " ^ body ^ ")" in
  "(forall " ^ binders vs ^ " " ^ body ^ ")"

let exists vs body =
  if vs = [] then body else
  let guards = List.filter_map valid_var vs in
  "(exists " ^ binders vs ^ " " ^ conj (guards @ [body]) ^ ")"

let exists_lattice_cex lattice body =
  match LatticeDefs.poset_elements lattice with
  | [] -> body
  | elems ->
    let bs = lattice_cex_binders lattice in
    let lets = List.map (fun name ->
        "(" ^ lat_const_sym name ^ " (" ^ lat_fn_sym name ^ " " ^ lat_cex_sym name ^ "))")
        elems in
    let body = "(let (" ^ String.concat " " lets ^ ") " ^ body ^ ")" in
    let body =
      match lattice_cex_axioms lattice with
      | [] -> body
      | ax -> conj (ax @ [body]) in
    "(exists (" ^ String.concat " " bs ^ ") " ^ body ^ ")"

(** {2 Declarations} *)

(** The constructors of [Ty]: for each one its name and the sorts of its
    arguments. [Fun] is always present. [order] supplies the finite
    declared poset for [Ord] and [oleq]. [lattice] supplies the declared
    generators for [Lat], [ljoin], [lmeet], and [lleq]; when [horn] is
    false, global symbolic up-set constants [|LC_cex_<c>|] and their
    monotonicity axioms are emitted alongside [|LC_<c>|]. *)
let declare_types ?(order = OrderDefs.empty_poset)
    ?(lattice = LatticeDefs.empty_poset) ?(horn = false) ?(horn_scopes = []) ctors =
  (* A field symbol extends the quoted constructor symbol. *)
  let field sym i s =
    "(" ^ String.sub sym 0 (String.length sym - 1) ^ "." ^ string_of_int i
    ^ "| " ^ smt_sort s ^ ")" in
  let ctor (name, sorts) =
    let sym = cns_sym name (List.length sorts) in
    if sorts = [] then "(" ^ sym ^ ")" else
      "(" ^ sym ^ " "
      ^ String.concat " " (List.mapi (field sym) sorts) ^ ")" in
  let elements = OrderDefs.poset_elements order in
  let ord_ctors =
    "(O_Bot) (O_Top)"
    ^ String.concat "" (List.map (fun e -> " (" ^ ord_const_sym e ^ ")") elements) in
  let n_elems = List.length elements in
  let elem_pairs =
    let clauses = ref [] in
    for i = 1 to n_elems do
      let ci = ord_const_sym (List.nth elements (i - 1)) in
      let uppers = ref [] in
      for j = 1 to n_elems do
        if i <> j && OrderDefs.poset_leq_id order i j then
          uppers := ("(= y " ^ ord_const_sym (List.nth elements (j - 1)) ^ ")") :: !uppers
      done;
      match List.rev !uppers with
      | [] -> ()
      | [u] -> clauses := ("(and (= x " ^ ci ^ ") " ^ u ^ ")") :: !clauses
      | us -> clauses := ("(and (= x " ^ ci ^ ") (or " ^ String.concat " " us ^ "))") :: !clauses
    done;
    List.rev !clauses in
  let oleq_body =
    let base = ["(= x y)"; "(= x O_Bot)"; "(= y O_Top)"] @ elem_pairs in
    "(or " ^ String.concat " " base ^ ")" in
  let ord =
    "(declare-datatypes ((Ord 0)) ((" ^ ord_ctors ^ ")))\n\
     (define-fun oleq ((x Ord) (y Ord)) Bool " ^ oleq_body ^ ")\n" in
  let lat_elems = Array.of_list (LatticeDefs.poset_elements lattice) in
  let k = Array.length lat_elems in
  let m = if k = 0 then 1 else k + 1 in
  let zeros = String.make m '0' and ones = String.make m '1' in
  let lat_header =
    Printf.sprintf
      "(define-sort Lat () (_ BitVec %d))\n\
       (define-fun L_Bot () Lat #b%s)\n\
       (define-fun L_Top () Lat #b%s)\n\
       (define-fun ljoin ((x Lat) (y Lat)) Lat (bvor x y))\n\
       (define-fun lmeet ((x Lat) (y Lat)) Lat (bvand x y))\n\
       (define-fun lleq ((x Lat) (y Lat)) Bool (= (bvor x y) y))\n"
      m zeros ones in
  let lat_consts =
    if k = 0 then ""
    else
      let buf = Buffer.create 256 in
      for i = 1 to k do
        let name = lat_elems.(i - 1) in
        let bits = String.init k (fun r ->
            if LatticeDefs.poset_leq_id lattice (r + 1) i then '1' else '0') in
        Buffer.add_string buf
          (Printf.sprintf
             "(define-fun %s ((b Bool)) Lat (concat (ite b #b1 #b0) #b%s))\n"
             (lat_fn_sym name) bits)
      done;
      if not horn then (
        for i = 0 to k - 1 do
          Buffer.add_string buf
            (Printf.sprintf "(declare-const %s Bool)\n" (lat_cex_sym lat_elems.(i)))
        done;
        List.iter (fun ax ->
            Buffer.add_string buf (Printf.sprintf "(assert %s)\n" ax))
          (lattice_cex_axioms lattice);
        for i = 0 to k - 1 do
          let name = lat_elems.(i) in
          Buffer.add_string buf
            (Printf.sprintf "(define-fun %s () Lat (%s %s))\n"
               (lat_const_sym name) (lat_fn_sym name) (lat_cex_sym name))
        done);
      List.iter (fun ks ->
          if ks >= 0 && ks < k then
            let mask = "1" ^ String.init k (fun r -> if r < ks then '1' else '0') in
            Buffer.add_string buf
              (Printf.sprintf
                 "(define-fun %s ((x Lat) (y Lat)) Bool (= (bvand #b%s (bvor x y)) (bvand #b%s y)))\n\
                  (define-fun %s ((x Lat) (y Lat)) Bool (= (bvand #b%s x) (bvand #b%s y)))\n"
                 (lat_leq_sym ks) mask mask (lat_eq_sym ks) mask mask))
        (List.sort_uniq compare horn_scopes);
      Buffer.contents buf in
  ord ^ lat_header ^ lat_consts
  ^ "(declare-datatypes ((Ty 0)) (((Fun (Fun.0 Ty) (Fun.1 Ty)) "
  ^ String.concat " " (List.map ctor ctors) ^ ")))"

(** Whether an SMT-LIB token is a symbol [declare_types] defines: the sorts,
    constructors, fields and functions of [Ty], [Ord], and [Lat]. Kept beside
    [declare_types] so that the two change together. *)
let datatype_symbol tok =
  List.mem tok ["Ty"; "Ord"; "Lat"; "Fun"; "Fun.0"; "Fun.1";
                "O_Bot"; "O_Top"; "oleq";
                "L_Bot"; "L_Top"; "ljoin"; "lmeet"; "lleq"]
  || String.starts_with ~prefix:"|T_" tok
  || String.starts_with ~prefix:"|Ex" tok
  || String.starts_with ~prefix:"|OC_" tok
  || String.starts_with ~prefix:lat_const_prefix tok
  || String.starts_with ~prefix:"lleq_k" tok
  || String.starts_with ~prefix:"leq_k" tok

(** Whether SMT-LIB text names a symbol [declare_types] defines. *)
let mentions_datatypes text =
  List.exists datatype_symbol
    (String.split_on_char ' ' (String.map (function
         | '(' | ')' | '\n' | '\t' -> ' ' | c -> c) text))

(** {2 The solver process} *)

(** The outcome of one step in a quantified portfolio: either the tactic ran
    and returned [Unknown] with a solver reason, or the shared deadline
    expired before the tactic could start. *)
type portfolio_step =
  | Step_unknown of string * string
  | Step_skipped of string

(** The reason a solver or checker returned [Unknown]. A single-step query
    carries its raw reason string; a quantified portfolio keeps every
    step's outcome in execution order. *)
type unknown_reason =
  | Single of string
  | Portfolio of portfolio_step list

type answer = Sat | Unsat | Unknown of unknown_reason

type solver_state = Running | Timed_out | Closed

(** How many seconds to wait for a solver. *)
type waits = {
  (* Beyond its own limit, or for what no limit covers. *)
  grace : float;
  (* For the answer to a query that the solver was given no limit for. *)
  unlimited : float;
}

type solver = {
  command : string;
  name : string;
  rlimit : int;
  timeout_ms : int;
  waits : waits;
  mutable ic : in_channel;
  mutable oc : out_channel;
  (* Commands that [flush_commands] has yet to write. *)
  pending : Buffer.t;
  mutable state : solver_state;
  (* Live cvc5 commands, newest first. Each push saves the previous tail. *)
  mutable context : string list;
  mutable saved : string list list;
}

exception Solver_failure of string

(* The five minutes of grace have to cover what the solver's time limit does
   not: reading the declarations, being slow to notice the limit, and waiting
   for a processor. A query without a limit gets a week. *)
let default_waits = { grace = 300.; unlimited = 7. *. 24. *. 3600. }

(* The fewest resource units per second that we expect of a live solver. Z3
   mostly counts more than a million, but a nonlinear quantified goal went down
   to 70 000, and a loaded machine can be several times slower. *)
let slowest_rate = 1000.

(* Z3 counts a query's resources against the base limit times one of these.
   Quantifier elimination counts in smaller units. *)
let plain_scale = 10
let qe_scale = 100

(** The largest limits that z3 can be given: its parameters are unsigned 32-bit
    integers, and it gets the resource limit scaled. *)
let max_timeout_ms = 0xFFFF_FFFF
let max_rlimit = max_timeout_ms / qe_scale

let in_path prog =
  if String.contains prog '/' then Sys.file_exists prog else
  let path = try Sys.getenv "PATH" with Not_found -> "" in
  List.exists (fun dir ->
      dir <> "" && Sys.file_exists (Filename.concat dir prog))
    (String.split_on_char ':' path)

(** When set, every command sent to a solver is copied here, and every
    answer read back follows it as a comment line [; -> answer], or
    [; diagnostic: (error ...)] for an error, so the transcript still
    replays as SMT-LIB. *)
let log : out_channel option ref = ref None

let stopped_responding s = Solver_failure (s.name ^ " stopped responding")

(* Every write to a solver goes through here: a write to one that has exited
   would otherwise end the compiler with SIGPIPE. The signal is ignored only
   meanwhile, so it still ends [invargent ... | head], and a solver does not
   inherit the setting. An [-auto] time limit can raise in between, so the old
   behaviour comes back before any exception goes on. [Fun.protect] would wrap
   one that the restoring itself lets in. *)
let writing f =
  let saved = Sys.signal Sys.sigpipe Sys.Signal_ignore in
  match f () with
  | () -> Sys.set_signal Sys.sigpipe saved
  | exception exn -> Sys.set_signal Sys.sigpipe saved; raise exn

(* Kill the process of [s] and reap it. *)
let terminate s =
  let proc = s.ic, s.oc in
  try
    (try Unix.kill (Unix.process_pid proc) Sys.sigkill
     with Unix.Unix_error _ -> ());
    ignore (Unix.close_process proc)
  with Unix.Unix_error _ | Sys_error _ -> ()

(* Any later use of [s] reports that it has stopped. *)
let unanswered s seconds =
  terminate s;
  Solver_failure (Printf.sprintf "%s has not answered for %.0f s" s.name seconds)

(* [allowance seconds] is a function that returns how much of [seconds] is left.
   A step from one call to the next counts for at most a second, which is as
   long as [wait] takes, so the time for which the machine sleeps or the job is
   stopped does not use up the allowance. *)
let allowance seconds =
  let left = ref seconds and last = ref (Unix.gettimeofday ()) in
  fun () ->
    let now = Unix.gettimeofday () in
    left := !left -. Float.max 0. (Float.min 1. (now -. !last));
    last := now;
    !left

(* Wait until a descriptor may be ready, for at most [seconds] and at most one
   second. Return whether it may be. *)
let wait read write seconds =
  match Unix.select read write [] (Float.min seconds 1.) with
  | [], [], _ -> false
  | _ | exception Unix.Unix_error (Unix.EINTR, _, _) -> true

(** Pass on the commands that [send] has buffered. A solver that reads none of
    them for its grace period has failed. *)
let flush_commands s =
  let text = Buffer.to_bytes s.pending in
  Buffer.clear s.pending;
  let grace = s.waits.grace in
  let rec from ?(remaining = allowance grace) start =
    if start < Bytes.length text then
      let fd = Unix.descr_of_out_channel s.oc in
      match Unix.single_write fd text start (Bytes.length text - start) with
      | written -> from (start + written)
      | exception Unix.Unix_error ((Unix.EAGAIN | Unix.EWOULDBLOCK), _, _) ->
        let seconds = remaining () in
        if seconds <= 0. then raise (unanswered s grace);
        ignore (wait [] [fd] seconds);
        from ~remaining start
      | exception Unix.Unix_error (Unix.EINTR, _, _) -> from ~remaining start in
  try writing (fun () -> from 0)
  with Unix.Unix_error _ | Sys_error _ -> raise (stopped_responding s)

let send ?(record=true) s cmd =
  Buffer.add_string s.pending cmd;
  Buffer.add_char s.pending '\n';
  match !log with
  | Some ch when record -> output_string ch cmd; output_char ch '\n'
  | Some _ -> ()
  | None -> ()

(* No answer comes near this many bytes. *)
let longest_line = 1 lsl 20

(* Read one line. [remaining ()] is how many more seconds the reply may take,
   and [expired ()] raises once none are left. *)
let input_within s ~remaining ~expired ic =
  let buf = Buffer.create 64 in
  let rec loop () =
    let seconds = remaining () in
    if seconds <= 0. then expired ()
    else match input_char ic with
    | '\n' -> Buffer.contents buf
    | _ when Buffer.length buf >= longest_line ->
      terminate s;
      raise (Solver_failure (s.name ^ " wrote a line that does not end"))
    | c -> Buffer.add_char buf c; loop ()
    | exception Sys_blocked_io ->
      ignore (wait [Unix.descr_of_in_channel ic] [] seconds);
      loop () in
  loop ()

(* A reader for one reply, which fails the solver after [patience] seconds in
   all. Whatever the solver writes instead of a reply does not extend them. *)
let input_reply s patience =
  input_within s ~remaining:(allowance patience)
    ~expired:(fun () -> raise (unanswered s patience))

(* Read one answer. Like [send], copy it to the log unless [record] is false;
   the reply to an unrecorded command stays out with it. An error can answer
   an earlier command that printed nothing, so it is logged in either case, as
   a diagnostic rather than as the answer to the last command. [input] returns
   one line, so either stays one comment. *)
let rec read_line ?input ?(record=true) s =
  let input = match input with
    | Some input -> input
    | None -> input_reply s s.waits.grace in
  match input s.ic with
  | exception End_of_file ->
    raise (stopped_responding s)
  | line ->
    let line = String.trim line in
    if line = "" then read_line ~input ~record s
    else
      let is_error = String.starts_with ~prefix:"(error" line in
      (match !log with
       | Some ch when record || is_error ->
         output_string ch (if is_error then "; diagnostic: " else "; -> ");
         output_string ch line; output_char ch '\n'
       | Some _ | None -> ());
      if is_error then raise (Solver_failure (s.name ^ ": " ^ line))
      else line

let is_z3 s = s.name = "z3"
let is_cvc5 s = String.starts_with ~prefix:"cvc5" s.name

(** Whether [Smt] configures both the wall-clock timeout and the resource limit
    for [s] (z3 and cvc5). Other backends ignore [rlimit], so their generic
    cancellation reasons remain [Ambiguous]. *)
let configures_limits s = is_z3 s || is_cvc5 s

(* The options and logic of a session. *)
let configure s =
  send s "(set-option :print-success false)";
  if is_cvc5 s then (
    send s ("(set-option :rlimit-per " ^ string_of_int s.rlimit ^ ")");
    send s ("(set-option :tlimit-per " ^ string_of_int s.timeout_ms ^ ")"))
  else (
    send s ("(set-option :timeout " ^ string_of_int s.timeout_ms ^ ")"));
  send s "(set-logic ALL)"

(** Raise [Solver_failure] unless the solver reads and answers. *)
let handshake ?record s =
  send ?record s "(echo \"ready\")";
  flush_commands s;
  let line = read_line ?record s in
  if not (String.starts_with ~prefix:"ready" line
          || String.starts_with ~prefix:"\"ready" line)
  then raise (Solver_failure (s.name ^ " answered " ^ line))

(* End the process of [s]. It should exit at the end of its input, which closes
   its output. One that stays silent instead is killed, and so is one that
   still writes, since no one will read it. *)
let stop s =
  try
    writing (fun () -> close_out_noerr s.oc);
    let fd = Unix.descr_of_in_channel s.ic in
    let remaining = allowance s.waits.grace in
    let rec await_exit () =
      let seconds = remaining () in
      if seconds > 0. && not (wait [fd] [] seconds) then await_exit () in
    await_exit ();
    terminate s
  with Sys_error _ -> ()  (* It has been terminated. *)

(** [start command ~rlimit ~timeout_ms] runs [command] (split on spaces),
    for example ["z3 -in"] or ["cvc5 --incremental"]. Each query is bounded
    by the solver's resource limit [rlimit], which does not depend on the
    load of the machine, and by [timeout_ms] as a safety net. A solver that
    keeps to neither is killed, and fails, after the time that [waits] allows.
    Raises [Not_found] when the program is not in [PATH]. *)
let start ?(waits=default_waits) command ~rlimit ~timeout_ms =
  let argv = List.filter ((<>) "")
      (String.split_on_char ' ' command) in
  let prog = match argv with p :: _ -> p | [] -> raise Not_found in
  if not (in_path prog) then raise Not_found;
  let ic, oc = Unix.open_process_args prog (Array.of_list argv) in
  let name = Filename.basename prog in
  let s = {command; name; rlimit; timeout_ms; waits; ic; oc; state = Running;
           pending = Buffer.create 4096; context = []; saved = []} in
  Unix.set_nonblock (Unix.descr_of_in_channel ic);
  Unix.set_nonblock (Unix.descr_of_out_channel oc);
  try
  (* Start each recorded session with fresh declarations and options. *)
  Option.iter (fun ch -> output_string ch "(reset)\n") !log;
  configure s;
  handshake s;
  s
  with exn ->
    (* Do not leave a solver that failed its handshake waiting on input. *)
    stop s;
    raise exn

(* A timed-out cvc5 process has been reaped. Keep tracking scope changes
   until the next check, so a popped diagnosis never needs replaying. *)
let add_to_context s cmd =
  if is_cvc5 s then s.context <- cmd :: s.context;
  if s.state = Running then send s cmd

let resume s =
  if s.state = Timed_out then (
    let fresh = start ~waits:s.waits s.command ~rlimit:s.rlimit ~timeout_ms:s.timeout_ms in
    s.ic <- fresh.ic;
    s.oc <- fresh.oc;
    s.state <- Running;
    List.iter (send s) (List.rev s.context))

let declare = add_to_context

(** Forget every declaration and assertion, and set the options again: the
    session continues as if just started, in the same transcript. *)
let reset s =
  s.context <- [];
  s.saved <- [];
  if s.state = Running then (send s "(reset)"; configure s)

let push s =
  if is_cvc5 s then s.saved <- s.context :: s.saved;
  add_to_context s "(push 1)"

let pop s =
  if is_cvc5 s then (
    match s.saved with
    | context :: rest -> s.context <- context; s.saved <- rest
    | [] -> raise (Solver_failure "cvc5: pop without push"));
  if s.state = Running then send s "(pop 1)"

let assert_ s term = add_to_context s ("(assert " ^ term ^ ")")
let declare_const s v =
  declare s ("(declare-const " ^ var_sym v ^ " " ^ smt_sort (var_sort v) ^ ")");
  match valid_var v with Some g -> assert_ s g | None -> ()

(** Classification of a solver's [unknown] reason. *)
type unknown_kind =
  | Resource_limit
  | Timeout
  | Ambiguous
  | Other

(* Unwrap a single-line SMT-LIB [(get-info :reason-unknown)] response to its
   string or symbol payload. Any other shape, or a blank payload, stays
   verbatim as the raw trimmed line. *)
let parse_reason_unknown raw =
  let s = String.trim raw in
  let len = String.length s in
  if len < 2 || s.[0] <> '(' || s.[len - 1] <> ')' then s
  else
    let body = String.trim (String.sub s 1 (len - 2)) in
    let key = ":reason-unknown" in
    let klen = String.length key and blen = String.length body in
    if blen <= klen || not (String.starts_with ~prefix:key body) then s
    else
      match body.[klen] with
      | ' ' | '\t' | '\n' | '\r' ->
        let inner = String.trim (String.sub body klen (blen - klen)) in
        let ilen = String.length inner in
        if ilen >= 2 && inner.[0] = '"' && inner.[ilen - 1] = '"' then
          let b = Buffer.create ilen in
          let rec scan i =
            if i = ilen - 1 then Some (Buffer.contents b)
            else if inner.[i] = '"' then
              if i + 1 < ilen - 1 && inner.[i + 1] = '"' then (
                Buffer.add_char b '"';
                scan (i + 2))
              else None
            else (
              Buffer.add_char b inner.[i];
              scan (i + 1)) in
          (match scan 1 with
           | Some text when String.trim text <> "" -> text
           | _ -> s)
        else if ilen >= 2 && inner.[0] = '|' && inner.[ilen - 1] = '|' then
          let text = String.sub inner 1 (ilen - 2) in
          if String.trim text <> ""
             && not (String.contains text '|') && not (String.contains text '\\')
          then text
          else s
        else if ilen > 0
                && not (String.exists (function
                    | ' ' | '\t' | '\n' | '\r' | '(' | ')' | '"' | '|' -> true
                    | _ -> false) inner)
        then inner
        else s
      | _ -> s

(** Classify a decoded [unknown] reason. Generic cancellation reasons such as
    Z3's [canceled] are [Ambiguous] when both a wall-clock timeout and a
    resource limit may be active. A non-positive [~timeout_ms] or [~rlimit]
    marks that limit as off. When only one limit is active, cancellation maps
    to it ([Resource_limit] or [Timeout]); when neither is active, it maps to
    [Other]. *)
let classify_reason ?timeout_ms ?rlimit reason =
  let r = String.lowercase_ascii reason in
  let has words = List.exists (contains r) words in
  let resource = has ["resource"; "rlimit"] in
  let timeout = has ["timeout"; "time limit"; "tlimit"] in
  let canceled = has ["canceled"; "cancelled"; "interrupted"] in
  if resource && timeout then Ambiguous
  else if resource then Resource_limit
  else if timeout then Timeout
  else if canceled then
    let has_timeout = match timeout_ms with Some ms -> ms > 0 | None -> true in
    let has_rlimit = match rlimit with Some r -> r > 0 | None -> true in
    match has_timeout, has_rlimit with
    | false, true -> Resource_limit
    | true, false -> Timeout
    | true, true -> Ambiguous
    | false, false -> Other
  else Other

(** Combine two per-step classifications in the powerset lattice
    [Other < {Resource_limit, Timeout} < Ambiguous]. [Other] is neutral,
    a single limit kind survives, and mixed limits or any [Ambiguous] step
    yield [Ambiguous]. *)
let combine_unknown_kind a b =
  match a, b with
  | Ambiguous, _ | _, Ambiguous -> Ambiguous
  | Other, k | k, Other -> k
  | Resource_limit, Resource_limit -> Resource_limit
  | Timeout, Timeout -> Timeout
  | Resource_limit, Timeout | Timeout, Resource_limit -> Ambiguous

let classify_step ?timeout_ms ?rlimit = function
  | Step_unknown (_, reason) -> classify_reason ?timeout_ms ?rlimit reason
  | Step_skipped _ -> Timeout

(** Classify a single or portfolio [Unknown] reason. For a portfolio, the
    outcome is the [combine_unknown_kind] join of its per-step classifications,
    with a skipped tactic counted as [Timeout], so an earlier step's limit or
    ambiguity is never hidden by a later step. Optional [~timeout_ms] and
    [~rlimit] are passed to [classify_reason] for each step. *)
let classify_unknown ?timeout_ms ?rlimit = function
  | Single reason -> classify_reason ?timeout_ms ?rlimit reason
  | Portfolio steps ->
    List.fold_left
      (fun acc step -> combine_unknown_kind acc (classify_step ?timeout_ms ?rlimit step))
      Other steps

let format_step = function
  | Step_unknown (tactic, r) ->
    tactic ^ ": " ^ (if String.trim r = "" then "unknown" else r)
  | Step_skipped tactic ->
    tactic ^ ": not run (deadline expired)"

(** Format an [Unknown] reason for diagnostics. A portfolio whose steps all
    ran and returned the same reason prints that reason once; differing or
    skipped steps print as [tactic: reason] entries separated by ["; "]. *)
let format_unknown_reason = function
  | Single reason -> reason
  | Portfolio [] -> ""
  | Portfolio (Step_unknown (_, first) :: rest)
    when List.for_all
           (function Step_unknown (_, r) -> r = first | Step_skipped _ -> false)
           rest ->
    first
  | Portfolio steps ->
    String.concat "; " (List.map format_step steps)

let read_answer ?input s =
  match read_line ?input s with
  | "sat" -> `Sat
  | "unsat" -> `Unsat
  | "timeout" -> `Unknown "timeout"
  | "unknown" ->
    send s "(get-info :reason-unknown)";
    flush_commands s;
    `Unknown (parse_reason_unknown (read_line ?input s))
  | line -> raise (Solver_failure (s.name ^ " answered " ^ line))

(* A single client deadline bounds the whole reply, including partial
   lines and the reason for [unknown], independently of [:tlimit-per].
   Drain buffered bytes before waiting on the descriptor. After expiry
   no late reply may reach the next query. *)
let cvc5_answer s deadline now =
  let exception Expired in
  let input = input_within s ~remaining:(fun () -> deadline -. now ())
      ~expired:(fun () -> raise Expired) in
  try read_answer ~input s
  with Expired ->
    terminate s;
    s.state <- Timed_out;
    Option.iter (fun ch -> output_string ch "; diagnosis deadline expired\n") !log;
    `Unknown "timeout"

(* How many seconds to wait for the answer to a query. [scale] and [ms] are the
   limits that z3 gets with the query; another solver keeps those of
   [configure]. The solver's own limit comes first, so its answer does not
   depend on this wait. Without a time limit, the time allowed grows with the
   resource limit. *)
let patience s ~scale ~ms =
  let ms = if is_z3 s then ms else s.timeout_ms
  and rlimit =
    if is_z3 s then scale * s.rlimit
    else if configures_limits s then s.rlimit
    else 0 in
  let limit =
    if ms > 0 then float_of_int ms /. 1000.
    else if rlimit > 0 then float_of_int rlimit /. slowest_rate
    else s.waits.unlimited in
  limit +. s.waits.grace

(* [deadline] is a Unix timestamp in seconds. Each z3 portfolio step
   gets the remaining allowance. Other backends besides z3 and cvc5
   only check for expiry before starting a query. *)
let check ?(quantified=false) ?(default_first=false) ?deadline ?(now=Unix.gettimeofday) s =
  let remaining_ms () = match deadline with
    | None -> Some s.timeout_ms
    | Some d ->
      let rem = (d -. now ()) *. 1000. in
      if rem <= 0. then None
      else
        let ms = max 1 (int_of_float (Float.ceil rem)) in
        Some (if s.timeout_ms > 0 then min s.timeout_ms ms else ms) in
  let run_step ~scale ~ms make_cmd =
    if is_z3 s then (
      send s ("(set-option :timeout " ^ string_of_int ms ^ ")");
      send s ("(set-option :rlimit " ^ string_of_int (scale * s.rlimit) ^ ")"));
    send s (make_cmd ms);
    flush_commands s;
    match deadline with
    | Some d when is_cvc5 s -> cvc5_answer s d now
    | _ -> read_answer ~input:(input_reply s (patience s ~scale ~ms)) s in
  let tactic t ms =
    let t = if ms = 0 then t else "(try-for " ^ t ^ " " ^ string_of_int ms ^ ")" in
    "(check-sat-using " ^ t ^ ")" in
  let plain _ = "(check-sat)" in
  (* Z3's quantifier elimination decides linear arithmetic over datatypes. Of
     its two tactics, [qe] decides more of the fixture obligations within
     the limits and counts resources more faithfully than [qe_rec]. Its
     resource units are smaller than the default strategy's, hence the
     scale. The [qsat] tactic goes first: it decides at once some
     obligations on which [qe] runs out of its time limit (#39). After a
     [push], plain [check-sat] uses the incremental solver, which frequently
     gives up on these quantified goals. When every step returns [Unknown],
     [portfolio] preserves every step's outcome in execution order. *)
  let rec portfolio acc = function
    | [] -> Unknown (Portfolio (List.rev acc))
    | (label, scale, cmd) :: rest as remaining ->
      match remaining_ms () with
      | None when acc = [] -> Unknown (Single "timeout")
      | None ->
        let skipped = List.map (fun (l, _, _) -> Step_skipped l) remaining in
        Unknown (Portfolio (List.rev_append acc skipped))
      | Some ms ->
        match run_step ~scale ~ms cmd with
        | `Sat -> Sat
        | `Unsat -> Unsat
        | `Unknown reason -> portfolio (Step_unknown (label, reason) :: acc) rest in
  (* Quantified model definitions can need the default tactic. Invoke it
     explicitly so a pushed scope still uses the non-incremental strategy. *)
  let qelim = [
    "qsat", plain_scale, tactic "(then qsat smt)";
    "qe", qe_scale, tactic "(then qe smt)";
  ] in
  if quantified && is_z3 s && default_first then
    portfolio [] (("default", plain_scale, tactic "default") :: qelim)
  else if quantified && is_z3 s then
    portfolio [] qelim
  else
    match remaining_ms () with
    | None -> Unknown (Single "timeout")
    | Some ms ->
      resume s;
      match run_step ~scale:plain_scale ~ms plain with
      | `Sat -> Sat
      | `Unsat -> Unsat
      | `Unknown reason -> Unknown (Single reason)

(** Raise [Solver_failure] when the solver has stopped. A session that asked
    nothing would not notice otherwise. The exchange stays out of the log, but
    an error that an earlier command left does not. *)
let confirm_running s =
  if s.state = Running then handshake ~record:false s

let close s =
  let running = s.state = Running in
  s.state <- Closed;
  if running then (
    (try send ~record:false s "(exit)"; flush_commands s with Solver_failure _ -> ());
    stop s)
