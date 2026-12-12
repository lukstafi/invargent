import JCA.Stacks.Account

namespace JCA.Stacks

variable {Q A : Type} {c : Codec A} {M : List (Edge Q A)}

/-- Applies even to a dead end inside a reversed block. -/
theorem Walk.intermediate {n k x z} (p : Walk c M n k (encode c M x) z) :
    Fits (c.base^(x.height+n)) z := by
  have h := (p.account ((ledger_encode c M x 0 0 x).mpr (.refl _))).1
  rw [Nat.zero_add] at h
  exact h.fits

theorem Walk.bounds {n k x y} (p : Walk c M n k (encode c M x) (encode c M y)) :
    2*n ≤ k ∧ k ≤ budget c.base x.height n ∧ Fits (c.base^(x.height+n)) (encode c M y) :=
  ⟨p.read.1.low,p.read.1.high,p.intermediate⟩

variable (c M)

/-- The simulated path stays below the given register bound. The
    geometric upper bound is attained by repeated maximal pushes. -/
theorem estimates {n x y} (p : Path (Step M) n x y) :
    ∃ k, Path (Counter.Step (compile c M)) k (encode c M x) (encode c M y) ∧
      2*n ≤ k ∧ k ≤ budget c.base x.height n ∧
      Fits (c.base^(x.height+n)) (encode c M y) ∧
      Path (Safe (compile c M) (c.base^(x.height+n))) k (encode c M x) (encode c M y) := by
  obtain ⟨k,w⟩ := weight c M p
  exact ⟨k,w.walk.path,w.low,w.high,w.walk.intermediate,w.walk.read.2⟩

theorem bounded {n x y} (p : Path (Step M) n x y) (large : 1 < c.base) :
    ∃ k, Path (Counter.Step (compile c M)) k (encode c M x) (encode c M y) ∧
      2*n ≤ k ∧ k ≤ 5*(c.base^(x.height+n) - c.base^x.height) := by
  obtain ⟨k,q,lo,hi,_⟩ := estimates c M p
  exact ⟨k,q,lo,Nat.le_trans hi (budget_bound large ..)⟩

end JCA.Stacks
