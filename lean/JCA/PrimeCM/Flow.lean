import JCA.PrimeCM.Layout

namespace JCA.PrimeCM

variable {S : Type}

inductive Flow (p : Repeated.Program S) : Repeated.Config S → Repeated.Config S → Prop
  | refl (x) : Flow p x x
  | step {x y z} : p.next x = some y → Flow p y z → Flow p x z

namespace Flow
variable {p : Repeated.Program S} {x y z : Repeated.Config S}

theorem trans (a : Flow p x y) (b : Flow p y z) : Flow p x z := by
  induction a with
  | refl => exact b
  | step h _ ih => exact .step h (ih b)

theorem prepend (a : Flow p x y) (h : p.Halts y) : p.Halts x := by
  induction a with
  | refl => exact h
  | step s _ ih => exact .more s (ih h)

theorem shorten (a : Flow p x y) {n} (h : p.stops n x = true) :
    ∃ m, m ≤ n ∧ p.stops m y = true := by
  induction a generalizing n with
  | refl => exact ⟨n,Nat.le_refl _,h⟩
  | step s _ ih =>
    cases n with
    | zero => simp [Repeated.Program.stops,s] at h
    | succ n =>
      obtain ⟨m,le,t⟩ := ih (n := n) (by simpa [Repeated.Program.stops,s] using h)
      exact ⟨m,Nat.le_succ_of_le le,t⟩

end Flow
end JCA.PrimeCM
