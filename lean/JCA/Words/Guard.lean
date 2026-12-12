import JCA.Words.GuardWrite
import JCA.Words.GuardCount

namespace JCA.Words
variable {A X B : Type}

/-- A Boolean choice among word constraints requires no disjunction in
    the output. Two distinct letters suffice even for unbounded words. -/
theorem guard_iff (a b : A) (ne : a ≠ b) (cs : CNF B)
    (gs : List (Guard A X B)) (es : System A X) :
    Solvable (guardSystem a b cs gs es) ↔ ∃ σ v, Guarded σ v cs gs es := by
  constructor
  · rintro ⟨τ,h⟩
    exact ⟨_,_,Switch.extract ne τ h⟩
  · rintro ⟨σ,v,h⟩
    exact ⟨_,Switch.extend a b σ v h⟩

end JCA.Words
