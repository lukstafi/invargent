import JCA.OffsetRun.Necessity
import JCA.OffsetRun.Optimal
import JCA.OffsetRun.Fifth

namespace JCA.OffsetRun.Coverage
open Offsets
variable {n : Nat} {w : Labels n}

theorem collision (h : Covers w) {i : Fin n} {a b : Port n} (diff : a ≠ b)
    (p : Slot n) (z : Int) (safe : Safe i p z) (left : Hit w i p z a)
    (right : Hit w i p z b) : False := by
  obtain ⟨f,both,one⟩ := allocate a b diff p
  apply impossible h i f
  intro t
  by_cases eq : t = p
  · subst t
    refine ⟨z,safe,fun j hit => ?_⟩
    rcases both j hit with rfl|rfl
    · exact left
    · exact right
  · refine singleton h i f t ?_
    intro j k e g
    exact one j k (fun no => eq (e.symm.trans no)) (e.trans g.symm)

theorem unique (h : Covers w) (i : Fin n) {a b : Port n}
    (eq : w i a = w i b) : a = b := by
  apply Classical.byContradiction
  intro diff
  exact collision h diff (i := i) (false,i) (w i a) (by simp [Safe])
    (by simp [Hit]) (by simp [Hit,eq])

theorem identifies (h : Covers w) {i x : Fin n} {a b u v : Port n}
    (diff : a ≠ b) (eq : w i a + w x v = w i b + w x u) :
    i = x ∧ a = u ∧ b = v := by
  let z : Int := (w i a : Int) - w x u
  have must : (true,x) = (true,i) ∧ z = 0 := by
    apply Classical.byContradiction
    intro miss
    refine collision h diff (i := i) (true,x) z (fun e no => miss ⟨e,no⟩) ?_ ?_
    · simp only [Hit,if_true]
      exact ⟨u,by unfold z; omega⟩
    · simp only [Hit,if_true]
      exact ⟨v,by unfold z; omega⟩
  have same : x = i := congrArg Prod.snd must.1
  subst x
  have hz := must.2
  unfold z at hz
  exact ⟨rfl,unique h i (by omega),unique h i (by omega)⟩

/-- At the minimum number of ports there is no slack. One repeated
    difference would leave enough slots to put the group at a wrong origin. -/
theorem exact (positive : ∀ i j, 0 < w i j) :
    Covers w ↔ Offsets.Fresh w :=
  ⟨fun h => ⟨positive,fun i => unique h i,identifies h⟩,fun f => f.cover⟩

/-- The modular construction attains the smallest uniform port count
    and the best possible exponent in total written unary length at that count. -/
theorem sharp (n : Nat) :
    let v := (Mode.modular.key n).value (n := n)
    Covers v ∧ 2*labelSum v ≤ Short.space 1 * (n+1)^5 ∧
      ∀ w : Labels n, (∀ i j, 0 < w i j) → Covers w → n^5+n^2 ≤ 2*labelSum w := by
  intro v
  refine ⟨(Mode.modular.fresh n).cover,?_,fun _ pos h => optimal ((exact pos).mp h)⟩
  have sum := total_le _ _ (Mode.modular.le (n := n))
  apply Nat.le_trans _ (Short.space_degree n)
  unfold v Short.space allowance
  omega

end JCA.OffsetRun.Coverage
