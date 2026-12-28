(** Typed data structures for the rewritten search (#25, #349).

    Released under the GNU General Public Licence (version 2 or
    higher), NO WARRANTY of correctness etc. *)

module Pred = struct
  type kind =
    | Invariant
    | Postcondition

  type t = {
    id : int;
    kind : kind;
  }

  let make ~kind id = { id; kind }
  let id p = p.id
  let kind p = p.kind
  let is_postcond p = match p.kind with Postcondition -> true | Invariant -> false
  let equal a b = a.id = b.id && a.kind = b.kind

  (* Order by numeric ID first so map bindings match [Ints.elements] order. *)
  let compare a b =
    let c = Int.compare a.id b.id in
    if c <> 0 then c
    else match a.kind, b.kind with
      | Invariant, Invariant | Postcondition, Postcondition -> 0
      | Invariant, Postcondition -> -1
      | Postcondition, Invariant -> 1

  let pp ppf p =
    Format.fprintf ppf "X%d" p.id

  module Ordered = struct
    type nonrec t = t
    let compare = compare
  end

  module Set = Set.Make (Ordered)
  module Map = Map.Make (Ordered)
end

type raw_branch = {
  is_nonrec : bool;
  prem : Terms.formula;
  concl : Terms.formula;
}

type chi_use = {
  pred : Pred.t;
  arg : Terms.typ;
}

type chiK_use = {
  pred : Pred.t;
  arg : Terms.typ;
  param : Terms.typ;
  loc : Defs.loc;
}

type u_subst_branch = {
  is_nonrec : bool;
  chi_pos : chi_use list;
  chiK_neg : chiK_use list;
  chiK_pos : chiK_use list;
  prem : Terms.formula;
  concl : Terms.formula;
}

type subst_branch = {
  is_nonrec : bool;
  chi_pos : chi_use list;
  chiK_neg : chiK_use list;
  chiK_pos : chiK_use list;
  prem : Terms.formula;
  concl : Terms.formula;
}

type abd_branch = {
  is_nonrec : bool;
  chi_pos : (Pred.t * Terms.hvsubst) list;
  prem : Terms.formula;
  concl : Terms.formula;
}

type solution = {
  sol : Terms.answer Pred.Map.t;
  rol : Terms.answer Pred.Map.t;
}

type postcond_step = {
  sol : Terms.answer Pred.Map.t;
  branches : subst_branch list;
  abdsjelim : Terms.formula;
  dissoc_abdsj : bool;
  g_rol : Terms.answer Pred.Map.t;
  g_rol_brs : (Pred.t * Terms.answer * Terms.formula list) list;
}

type failure = {
  sort : Defs.sort;
  exn : exn;
  flags : Defs.solver_flags;
  limit : bool;
}

type arm_premise = Terms.formula * Terms.formula * Defs.loc

type written_contract = int * Terms.typ * Terms.formula

type package_entry =
  Terms.cns_name *
  (Defs.var_name list * Terms.formula * Terms.typ list *
   Terms.cns_name * Defs.var_name list)

type solve_result = {
  q_ops : Defs.quant_ops;
  residual : Terms.formula;
  sol : (int * Terms.answer) list;
  packages : package_entry list;
  flags : Defs.solver_flags;
  last_round : int;
}

let merge_flags (a : Defs.solver_flags) (b : Defs.solver_flags) : Defs.solver_flags = {
  deadcode = a.deadcode || b.deadcode;
  term_timeout = a.term_timeout || b.term_timeout;
  term_fail = a.term_fail || b.term_fail;
  num_timeout = a.num_timeout || b.num_timeout;
  num_candidates = a.num_candidates || b.num_candidates;
  num_fail = a.num_fail || b.num_fail;
  order_timeout = a.order_timeout || b.order_timeout;
  order_fail = a.order_fail || b.order_fail;
  iter_timeout = a.iter_timeout || b.iter_timeout;
  unfinished_postcond = a.unfinished_postcond || b.unfinished_postcond;
  unmet_postcond = Aux.unique_sorted (a.unmet_postcond @ b.unmet_postcond);
}

let merge_num_abd_flags (saved : Defs.solver_flags) (retry : Defs.solver_flags) : Defs.solver_flags = {
  retry with
  num_timeout = saved.num_timeout || retry.num_timeout;
  num_candidates = saved.num_candidates || retry.num_candidates;
  num_fail = saved.num_fail || retry.num_fail;
}

let not_converging ?(unmet = []) ~(flags : Defs.solver_flags) loc =
  let flags = { flags with iter_timeout = true; unmet_postcond = unmet } in
  let exn = Terms.NoAnswer (Defs.Type_sort, "Answers do not converge", None, loc) in
  { sort = Defs.Type_sort; exn; flags; limit = true }

let reachable_assert_msg = "assert false is reachable"

let is_reachable_assert = function
  | Terms.NoAnswer (_, msg, _, _) | Terms.Contradiction (_, msg, _, _) ->
    msg = reachable_assert_msg
  | _ -> false
