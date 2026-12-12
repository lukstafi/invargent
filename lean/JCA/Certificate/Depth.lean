import JCA.Certificate.Force

namespace JCA.Certificate
open Pattern
variable {S : Type} {rank : S → Nat} {n : Nat} {η : Inputs rank n}

namespace Plan

variable (A : Plan η)

/-- A measure counting marks, with repetitions allowed. Moving to a
    proper descendant removes at least the current mark. -/
def below (v : Tree rank) := A.marks.filter (fun w => decide (w.depth ≤ v.depth))

theorem fewer {v w : Tree rank} (yes : v ∈ A.marks) (lt : w.depth < v.depth) :
    (A.below w).length < (A.below v).length := by
  have subset : (A.below w).Sublist (A.below v) := by
    have eq : A.below w = (A.below v).filter (fun u => decide (u.depth ≤ w.depth)) := by
      simp only [below,List.filter_filter]
      congr 1
      funext u
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      omega
    rw [eq]
    exact List.filter_sublist
  apply Nat.lt_of_not_ge
  intro bad
  have eq := subset.eq_of_length_le bad
  have h : v ∈ A.below w := by rw [eq]; simp [below,yes]
  simp [below,Nat.not_le_of_gt lt] at h

theorem bounded (width : Nat) (count : ∀ v, (A.choices v).length ≤ width)
    (p : Term rank n) (ground : ∀ x, ¬ occurs x p) (marked : p.eval η ∈ A.marks) :
    ((A.project p).eval η).depth ≤ (A.below (p.eval η)).length * (width+1) := by
  cases p with
  | hole x => exact (ground x rfl).elim
  | node g args =>
    let v := eval η (node g args)
    let k := ((A.below v).length - 1) * (width+1)
    have pos : 0 < (A.below v).length :=
      List.length_pos_of_mem (show v ∈ A.below v by simp [below,v,marked])
    have total : (A.below v).length * (width+1) = k + width + 1 := by
      unfold k
      conv => lhs; rw [show (A.below v).length = (A.below v).length - 1 + 1 by omega,
        Nat.succ_mul]
      omega
    rw [total]
    by_cases yes : A.fixed v
    · rw [A.keep yes,eval]
      apply Tree.depth_le
      intro i
      have lt := child (η := η) args i
      have less := A.fewer marked lt
      have small := bounded width count (args i) (fun x h => ground x ⟨i,h⟩) (A.children yes i)
      have le : (A.below ((args i).eval η)).length ≤ (A.below v).length - 1 := by
        unfold v; omega
      exact Nat.le_trans small (Nat.le_trans (Nat.mul_le_mul_right _ le) (Nat.le_add_right k width))
    · rw [A.skip yes]
      apply Nat.le_trans (A.packing.depth (k := k) ?_)
      · have := count v; unfold v at *; omega
      intro ds mem
      obtain ⟨lt,next,_⟩ := A.selected mem
      have less := A.fewer marked lt
      have le : (A.below ((pick ds (node g args)).eval η)).length ≤
          (A.below v).length - 1 := by unfold v; omega
      have small := bounded width count (pick ds (node g args))
        (fun x h => ground x (pick_scope h)) next
      exact Nat.le_trans small (Nat.mul_le_mul_right _ le)
termination_by level p η
decreasing_by
  all_goals subst_vars
  · exact child args _
  · exact (A.selected mem).1

theorem depth (width : Nat) (count : ∀ v, (A.choices v).length ≤ width)
    (p : Term rank n) (marked : p.eval η ∈ A.marks) :
    ((A.project p).eval A.witness).depth ≤ A.marks.length * (width+1) := by
  rw [A.witness_eval]
  have h := A.bounded width count (lift (p.eval η)) (no_lift _) (by simpa)
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (List.length_filter_le _ _))

end Plan
end JCA.Certificate
