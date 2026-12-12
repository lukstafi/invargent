import JCA.RigidCode.RuleDelta

/- An input symbol costs its unary output marker and one cell.
   The marker's index may vary across symbols of the same alphabet. -/
namespace JCA.RigidCode
open Chains Stacks StackLog TwoVars

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : List (Edge Q A)) (cs : Binary.Cover (TwoRigid.Symbol (Ink M) (TwoVars.Tag M)))

def charge (u : A) := 2 * cs.number (.output false (.inl (0,.symbol u))) + 12

private theorem extend_cost (w : List A) (t : Log M) :
    payload cs (TwoVars.paint M 0 (extend M w t)) =
      payload cs (TwoVars.paint M 0 t) + (w.map (charge M cs)).sum := by
  induction w generalizing t with
  | nil => simp [extend]
  | cons u w ih =>
    rw [extend,ih,List.map_cons,List.sum_cons]
    change payload cs (.fork (.leaf (.inl (0,.symbol u))) (TwoVars.paint M 0 t)) + _ = _
    rw [payload_fork,payload_leaf,charge]
    omega

private theorem record_cost (q : Q) (w : List A) :
    payload cs (TwoVars.paint M 0 (record M ⟨q,[],w⟩)) =
      payload cs (TwoVars.paint M 0 (record M ⟨q,[],[]⟩)) + (w.map (charge M cs)).sum := by
  let p := TwoVars.paint M 0 (.fork (.leaf (.state q)) (word M []))
  change payload cs (.fork p (TwoVars.paint M 0 (extend M w (.leaf .bottom)))) =
    payload cs (.fork p (TwoVars.paint M 0 (.leaf .bottom))) + _
  rw [payload_fork,payload_fork,extend_cost]
  omega

open Turing
variable (T : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

def cost := charge (Turing.compile T qs as) (TwoVars.instanceOf T qs as []).constants

/-- Exact increment over the one-constant instance for the empty word. -/
theorem input_exact (w : List A) :
    (question T qs as w).writtenSize =
      (question T qs as []).writtenSize + (w.map (cost T qs as)).sum := by
  rw [question,question,TwoVars.instanceOf,TwoVars.instanceOf,TwoVars.pair,TwoVars.pair]
  apply system_delta
  exact record_cost _ _ _ _

theorem cost_range (u : A) :
    12 ≤ cost T qs as u ∧ cost T qs as u ≤ 2 * expansion qs.items.length as.items.length := by
  let c := (TwoVars.instanceOf T qs as []).constants
  have idx := c.number_lt (.output false (.inl (0,.symbol u)))
  have high : factor c ≤ expansion qs.items.length as.items.length := factor_bound T qs as []
  change 12 ≤ 2 * c.number (.output false (.inl (0,.symbol u))) + 12 ∧
    2 * c.number (.output false (.inl (0,.symbol u))) + 12 ≤ _
  unfold factor at high
  omega

theorem input_range (w : List A) :
    (question T qs as []).writtenSize + 12 * w.length ≤ (question T qs as w).writtenSize ∧
    (question T qs as w).writtenSize ≤ (question T qs as []).writtenSize +
      (2 * expansion qs.items.length as.items.length) * w.length := by
  rw [input_exact T qs as w]
  induction w with
  | nil => simp
  | cons u w ih =>
    have := cost_range T qs as u
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_succ]
    omega

end JCA.RigidCode
