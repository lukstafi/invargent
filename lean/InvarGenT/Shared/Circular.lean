import InvarGenT.Shared.Evaluate

namespace InvarGenT.Runtime.Shared.Run

def circular : Run where
  domain n k := 6 ≤ n ∧ OpeningClosure.stagedDomain n k ∧ k ≠ 6
  post n k r := OpeningClosure.stagedPost n k r ∧ (r = -5 ∨ r = 3)
  base := 3

theorem permitted {n k : Int} (ok : circular.domain n k) :
    circular.post n k 3 := by
  simp [circular,OpeningClosure.stagedDomain,OpeningClosure.stagedPost] at *
  omega

theorem pending_both {n : Int} (width : 6 ≤ n) (i : Bool) :
    ¬(circular.proposals n).enabled [] i := by
  intro h
  have base : circular.domain n 1 := ⟨width,by unfold OpeningClosure.stagedDomain; omega⟩
  have bad : circular.fixed n (probe n i 3) := h 3 ⟨⟨(),permitted base⟩,by simp⟩
  cases i <;> simp [fixed,probe,circular,OpeningClosure.stagedDomain,OpeningClosure.clip] at bad <;>
    omega

/-- Giving each probe the other one's unlicensed postcondition makes
    each admission succeed. The pair excludes a real result. -/
theorem cycle {n : Int} (width : 6 ≤ n) :
    (∀ i, (circular.proposals n).enabled [!i] i) ∧
    ¬(circular.proposals n).possible [false,true] 3 := by
  constructor
  · rintro i r ⟨⟨_,_,either⟩,other⟩
    obtain ⟨_,post,_⟩ := other (!i) (.head _)
    change OpeningClosure.stagedPost n (probe n (!i) r).2 r at post
    change circular.fixed n (probe n i r)
    cases i <;> rcases either with eq | eq <;> subst r <;>
      simp [fixed,probe,circular,OpeningClosure.stagedDomain,OpeningClosure.clip,
        OpeningClosure.stagedPost] at post ⊢ <;> omega
  · intro ok
    obtain ⟨_,post,_⟩ := ok.2 true (by simp)
    change OpeningClosure.stagedPost n (OpeningClosure.clip n 3) 3 at post
    unfold OpeningClosure.stagedPost OpeningClosure.clip at post
    omega

theorem no_trace {n : Int} (width : 6 ≤ n) {pool seen steps}
    (trace : OpeningClosure.Trace (circular.proposals n) pool steps seen) :
    steps = 0 ∧ seen = [] := by
  induction trace with
  | start => exact ⟨rfl,rfl⟩
  | @step _ _ batch _ used nonempty ih =>
    rw [ih.2] at used
    cases batch with
    | nil => contradiction
    | cons i _ => exact (pending_both width i (used _ (.head _)).2).elim

end InvarGenT.Runtime.Shared.Run
