import JCA.LocalSlots.Lift

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S X Y H Z : Type} {r : S → Nat}

variable (P : Program r X) (M : Program r Y)

open Restricted

variable {T : Type} {k : T → Nat} (F : Frames P.rank k)

/-- Non-erasure preserves each step of the original unification trace,
    even at a target valuation that does not encode a source valuation. -/
theorem carry (keep : F.Keeps) {q : X → P.Term H} (ok : Accept P q) (i : Bool) :
    Form (fun x => F.term (q x)) (fun x => F.term (Restricted.intro P i x))
      (fun y => F.term (Restricted.use P i y)) := by
  exact Old.forward P.xs q _ _ (P.beta i) P.alphabet F keep (ok i)

/-- Interpret old constructors literally and serialize every other
    application as a list using the arrow. -/
theorem transport {q : X → P.Term H} (ok : Accept P q) (sep : NoCross P) :
    Local P M (fun x => (load M).term ((save P).term (q x))) := by
  simp only [← stored]
  intro i
  have h := carry P (through P M) (faithful P M) ok i
  simp only [Restricted.intro,Restricted.use,unchanged] at h
  constructor
  · obtain ⟨_,⟨θ,e⟩,b,f⟩ := h.1
    exact ⟨θ,fun x => ⟨b,(e x).symm.trans (f x)⟩⟩
  · intro μ k
    obtain ⟨d,m⟩ := (open_iff P M sep i _).mp k
    obtain ⟨c,f⟩ := h.2 _ ⟨μ,fun _ => rfl⟩ d (funext m)
    intro x
    refine ⟨c,?_⟩
    rw [after_eval,← funext f]
    exact m x

end JCA.LocalSlots
