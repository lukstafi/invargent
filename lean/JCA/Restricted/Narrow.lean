import JCA.Restricted.Raise

namespace JCA.Restricted.Tagged
open Programs Binary Binary.Problem Binary.Signature Pattern Branching Decision

variable {G I H X : Type} {L : Layout (G ⊕ I)} {R : Problem L H}

theorem old_height (q : Term X) : height (old.term q) = height q := by
  induction q with
  | hole => rfl
  | node b args ih =>
    simp only [old,Frames.term,sub,height] at *
    simp only [ih]
    rfl

variable [DecidableEq H] [DecidableEq I] (E : R.Index) (A : Wide.Template H I)

def bound := max 3 (max (Wide.top E.variables (Fixed.K E)) (Wide.top E.coords A))

theorem depth (t : Raw) : Bounded (program E A t) (bound E A) := by
  have three : 3 ≤ bound E A := Nat.le_max_left ..
  intro i
  constructor
  · rintro (v|(p|v))
    · change height (K E t i (.inl v)) ≤ _
      rw [K,Wide.rename_height,old_height]
      exact Nat.le_trans (Wide.top_le _ _ _ _)
        (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
    · exact Nat.le_trans (show 1 ≤ 3 by decide) three
    · exact Nat.le_trans (show 2 ≤ 3 by decide) three
  · rintro (y|⟨v,_|_⟩)
    · change height (U A t i (.inl y)) ≤ _
      rw [U,old_height,Wide.rename_height]
      exact Nat.le_trans (Wide.top_le _ _ _ _)
        (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
    · exact Nat.le_trans (show 1 ≤ 3 by decide) three
    · refine Nat.le_trans ((height_iff _).mp ?_) three
      intro j
      change Within 2 (if j.val = 0 then hole (.inr v) else
        old.term ((Grid.shape v).sub (fun w => hole (Sum.inr (α := H ⊕ I) w))))
      split
      · trivial
      rw [height_iff,old_height,Wide.rename_height]
      rcases v with ⟨(_|_|x|⟨l,u⟩),_⟩
      · exact Nat.le_succ _
      · exact Nat.le_succ _
      · exact nomatch x
      · exact Nat.le_refl _

variable {J C : Type} [DecidableEq J] [DecidableEq C] [DecidableEq X]
    (M : Chains.System J C X) (x : X)

def instanceOf (w : Chains.Data C) :=
  program (Fixed.Pin.E M x) (Wide.template M x) (Fixed.Pin.word M w)

theorem instance_iff (w : Chains.Data C) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.Inhabits (instanceOf M x w) alphabet Γ inv ↔ ∃ d, M.Solves d ∧ d x = w :=
  (reduction _ _ _ _ (Wide.fits M x w) (Chains.atom none M.base) Γ inv).trans
    (((Fixed.Pin.pin M x w).chains none).trans (exists_congr (Fixed.Pin.solves M x w)))

/-- All symbol occurrences *inside* the index terms have arity at most
    two. Both the height bound and the index language stay fixed. -/
theorem bounded (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    ∃ k, ∀ w,
      Bounded (instanceOf M x w) k ∧
      (∀ s, Tagged.rank s ≤ 2) ∧
      (Core.Inhabits (instanceOf M x w) alphabet Γ inv ↔ ∃ d, M.Solves d ∧ d x = w) :=
  ⟨_,fun w => ⟨depth _ _ _,binary,instance_iff M x w Γ inv⟩⟩

end JCA.Restricted.Tagged
