import JCA.Designated.Padding
import JCA.Designated.Check

namespace JCA.Designated.Seed
open Pattern Certificate

variable {S B : Type} {rank : S → Nat} {n : Nat}
    (U K : Mask n) (order : Comparison n) [DecidablePred U] [DecidablePred K]
    [DecidableRel order] [DecidableEq B]

def firstPad (b : Branch rank) (e : Eqn rank (Var n B)) :=
  (lists (names n) n).find? (fun xs => decide (Scoped U K order (padEq b xs e)))

def repair (packing : Packing rank) (e : Eqn rank (Var n B)) :=
  match packing with
  | .unary .. => e
  | .branching b _ => padEq b ((firstPad U K order b e).getD []) e

theorem repair_iff (packing : Packing rank) (e : Eqn rank (Var n B))
    (t : Var n B → Tree rank) :
    (repair U K order packing e).lhs.eval t = (repair U K order packing e).rhs.eval t ↔
      e.lhs.eval t = e.rhs.eval t := by
  cases packing with
  | unary => exact Iff.rfl
  | branching => exact pad_iff ..

variable {e : Eqn rank (Var n B)} {ds : List Nat} {x : Var n B}
  {p : Pattern rank (Var n B)}

theorem repair_scope (packing : Packing rank) (w : Walk e.lhs e.rhs ds x p)
    (ok : Scoped U K order e) :
    Scoped U K order (repair U K order packing (Eqn.mk (hole x) p)) := by
  let a := Eqn.mk (hole x) p
  have sub (i) (h : Uses a i) : Uses e i :=
    (uses_iff ..).mpr (w.origin _ ((uses_iff ..).mp h))
  have enough (f : Eqn rank (Var n B)) (eq : ∀ i, Uses f i ↔ Uses e i) :
      Scoped U K order f := by simp only [Scoped,eq]; exact ok
  cases packing with
  | unary unary _ =>
    exact enough a fun i => ⟨sub i,fun h =>
      (uses_iff ..).mpr (monadic unary w _ ((uses_iff ..).mp h))⟩
  | branching b z =>
    let xs := (names n).filter (fun i => decide (Uses e i))
    have mem : xs ∈ lists (names n) n := by
      rw [lists_iff]
      exact ⟨Nat.le_trans (List.length_filter_le _ _) (by simp [names]),fun _ _ => mem_names _⟩
    have good : Scoped U K order (padEq b xs a) := by
      apply enough
      intro i
      rw [pad_uses]
      have hit : i ∈ xs ↔ Uses e i := by simp [xs]
      rw [hit]
      exact ⟨fun h => h.elim id (sub i),.inl⟩
    change Scoped U K order (padEq b ((firstPad U K order b a).getD []) a)
    cases h : firstPad U K order b a with
    | none => exact (List.find?_eq_none.mp h xs mem (decide_eq_true good)).elim
    | some ys =>
      unfold firstPad at h
      have found := List.find?_some h
      exact of_decide_eq_true found

theorem repair_weak (packing : Packing rank) (w : Walk e.lhs e.rhs ds x p)
    (ok : Scoped U K order e ∨ Valid U [e]) :
    let a := repair U K order packing (Eqn.mk (hole x) p)
    Scoped U K order a ∨ Valid U [a] := by
  rcases ok with scope | valid
  · exact .inl (repair_scope U K order packing w scope)
  · refine .inr (fun b => ?_)
    obtain ⟨play,l,v⟩ := valid b
    refine ⟨play,l,fun t i m => ?_⟩
    cases List.mem_singleton.mp m
    exact (repair_iff ..).mpr (w.force (v t _ (.head _)))

end JCA.Designated.Seed
