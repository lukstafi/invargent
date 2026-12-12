import JCA.Constants.Minimal
import JCA.Constants.Relations

namespace JCA.Constants
open Pattern

variable {S : Type} {rank : S → Nat} {n : Nat} {U : Fin n → Prop}
    {P Q : Fin n → Pattern rank (Fin n)}

theorem roots_mono (p : Canonical U P) (q : Canonical U Q) (le : Below P Q) :
    (roots P).Sublist (roots Q) := by
  have same : (roots P).filter (fun i => self i (Q i)) = roots P := by
    apply List.filter_eq_self.mpr
    intro i mem
    apply (self_iff ..).mpr
    have h := ((mem_roots P i).mp mem).symm.trans (le i)
    cases e : Q i with
    | node => rw [e,sub] at h; contradiction
    | hole j =>
      rw [e,sub] at h
      have := (p.origin _ _ h.symm).1
      have := (q.origin _ _ e).1
      rw [show i = j by omega]
  rw [← same]
  exact List.Sublist.filter _ List.filter_sublist

theorem fixed_rank (only : ∀ s, rank s = 0) (p : Canonical U P) (q : Canonical U Q)
    (le : Below P Q) (small : (emit P).length ≤ (emit Q).length) : P = Q := by
  have size : (roots Q).length ≤ (roots P).length := by
    have := split_length Q
    have := split_length P
    omega
  have same := (roots_mono p q le).eq_of_length_le size
  funext i
  have h := le i
  cases e : Q i with
  | node s args =>
    rw [e,leaf_eq only,sub_lift] at h
    exact h.trans (leaf_eq only s args).symm
  | hole j =>
    have mem := (mem_roots Q j).mpr (q.origin _ _ e).2
    rw [← same] at mem
    rw [e,sub] at h
    exact h.trans ((mem_roots P j).mp mem)

/-- Strict generalization deletes at least one equation in canonical
    form. A proper inclusion chain has at most n steps. -/
theorem strict_rank (only : ∀ s, rank s = 0) (A : Alphabet rank)
    (p : Canonical U P) (q : Canonical U Q)
    (le : Included (inst P) (inst Q)) (ne : inst Q ≠ inst P) :
    (emit Q).length < (emit P).length := by
  apply Nat.lt_of_not_ge
  intro small
  exact ne (congrArg inst (fixed_rank only p q ((below_iff only A q).mpr le) small).symm)

end JCA.Constants
