import JCA.Words.GuardWrite
import JCA.Words.GuardCount
import JCA.Words.Number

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

theorem numbered_guard_iff [DecidableEq A] [DecidableEq X] [DecidableEq B]
    (a b : A) (ne : a ≠ b) (cs : CNF B) (gs : List (Guard A X B)) (es : System A X) :
    Solvable (number (guardSystem a b cs gs es)) ↔ ∃ σ v, Guarded σ v cs gs es :=
  (number_iff _).trans (guard_iff a b ne cs gs es)

end JCA.Words
