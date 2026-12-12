import JCA.LocalSlots.Inhabited

namespace JCA.LocalSlots.Old
open Programs Pattern Branching

variable {S T X H B G : Type} {r : S → Nat} {k : T → Nat}

variable {D C : Bool → Constraint r X}

theorem vacuous (none : ∀ _ : X, False) (ok : Feasible D C) : HasAnswer D C := by
  refine ⟨Empty,[],fun i => ?_⟩
  obtain ⟨g,h,f⟩ := ok i
  refine ⟨⟨g,⟨Empty.elim,by simp [Holds]⟩,h⟩,?_⟩
  intro v _ _
  rw [show v = g from funext (fun x => (none x).elim)]
  exact f

theorem feasible {P : Program r X} (syms : Roster S) (decl : Compiles P D C)
    (ok : Feasible D C) (sep : Restricted.NoCross P) :
    HasPrefixAnswer P.univ P.premise P.conclusion ↔ HasAnswer D C := by
  by_cases h : Nonempty (Tree r)
  · obtain ⟨a⟩ := h
    exact inhabited_translation syms decl a sep
  · have none (x : X) : False := h ⟨(ok false).choose x⟩
    rw [decl.raw_equations]
    refine iff_of_true (vacuous none ?_) (vacuous none ok)
    intro i
    obtain ⟨g,a,b⟩ := ok i
    exact ⟨_,P.extend.holds a,P.extend.holds b⟩

/-- For the paper's two-MGU translation, the existing feasibility
    assumption suffices. No extra hypothesis on the old alphabet. -/
theorem prepared (syms : Roster S) (xs : Roster X) (ok : Feasible D C) :
    let P := (prepare xs ok).program
    Restricted.NoCross P →
      (HasPrefixAnswer P.univ P.premise P.conclusion ↔ HasAnswer D C) :=
  feasible syms (prepare xs ok).compiles ok

end JCA.LocalSlots.Old
