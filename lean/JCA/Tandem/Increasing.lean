import JCA.Tandem.Series

namespace JCA.Tandem.Series
open Words
variable {S H : Type} {rank : S → Nat} {n : Nat} {s : Signature rank}
    {P : Place (n+1) → Pattern rank H}

structure Chain (s : Signature rank) (w : Fin (n+1) → List (Letter rank))
    (f : Fin (n+1) → Fin (n+1)) : Prop where
  init : w 0 = [s.g]
  step : ∀ i : Fin n, w i.succ = w i.castSucc ++ w (f i.castSucc)

namespace Chain
variable {w : Fin (n+1) → List (Letter rank)} {f : Fin (n+1) → Fin (n+1)}
    (r : Chain s w f)
include r

theorem positive (i) : 0 < (w i).length := by
  induction i using Fin.induction with
  | zero => simp [r.init]
  | succ j ih => rw [r.step,List.length_append]; omega

theorem strict (i j) (lt : i < j) : (w i).length < (w j).length := by
  induction j using Fin.induction with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ j ih =>
    have inc : (w j.castSucc).length < (w j.succ).length := by
      rw [r.step,List.length_append]
      have := r.positive (f j.castSucc)
      omega
    by_cases eq : i = j.castSucc
    · rwa [eq]
    · have a : j.succ.val = j.castSucc.val + 1 := rfl
      exact Nat.lt_trans (ih (by omega)) inc

/-- The sample supplies the order that a prefix normally enforces.
    Choosing a later input would make the next word longer than itself. -/
theorem earlier (i) : f i ≤ i := by
  by_cases lt : i.val < n
  · let j : Fin n := ⟨i.val,lt⟩
    have id : j.castSucc = i := rfl
    have h := congrArg List.length (r.step j)
    rw [id,List.length_append] at h
    have pos := r.positive i
    by_cases eq : j.succ = f i
    · rw [eq] at h; omega
    apply Nat.le_of_not_lt
    intro gt
    have a : j.succ.val = i.val + 1 := rfl
    have bigger := r.strict j.succ (f i) (by omega)
    omega
  · omega

theorem separate {i j} (eq : w i = w j) : i = j := by
  rcases Nat.lt_trichotomy i.val j.val with a|b|c
  · exact (Nat.ne_of_lt (r.strict i j a) (congrArg List.length eq)).elim
  · exact Fin.ext b
  · exact (Nat.ne_of_lt (r.strict j i c) (congrArg List.length eq.symm)).elim

theorem determined (same : ∀ i, f i = i) : w = word s n := by
  funext i
  induction i using Fin.induction with
  | zero => rw [r.init]; rfl
  | succ i ih => rw [r.step,same,ih,double]

end Chain
end JCA.Tandem.Series
