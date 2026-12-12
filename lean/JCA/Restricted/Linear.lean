import JCA.Restricted.Observe

namespace JCA.Restricted
open Programs Pattern
variable {S X H Y : Type} {r : S → Nat} (P : Program r X)

/-- Each β occurs at most once in its entire K tuple. Each γ occurs
    at most once in its entire U tuple. Unmentioned names are allowed. -/
def Independent := ∀ i, Linear P.xs.items (intro P i) ∧ Linear (P.beta i).items (use P i)

section Check
variable [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]

def independent := [false,true].all fun i =>
  decide ((P.xs.items.flatMap fun x => (intro P i x).vars).Nodup) &&
  decide (((P.beta i).items.flatMap fun y => (use P i y).vars).Nodup)

theorem independent_iff : independent P = true ↔ Independent P := by
  simp [independent,Independent,Linear,Bool.forall_bool]

end Check

/-- A field variable absent from K can be varied freely at a single
    live instance. An acceptable scheme forces U to accept every
    possible value at such a coordinate. -/
theorem absent {Q : X → P.Term H} (ok : Accept P Q) (i : Bool) (y : P.β i)
    (unused : ¬ ∃ x, occurs y (intro P i x)) (t : P.Ty) : Sees (use P i y) t := by
  classical
  obtain ⟨g,h,b,e⟩ := (ok i).1
  let d := fun z => if z = y then t else b z
  have same : g = P.introIndices i d := by
    funext x
    exact (e x).trans (congr_eval _ fun z o =>
      (if_neg (show z ≠ y from fun h => unused ⟨x,h ▸ o⟩)).symm)
  obtain ⟨c,f⟩ := (ok i).2 g h d same
  simpa [d] using (show Sees (use P i y) (d y) by rw [f]; exact seen _ _)

def Agrees (g h : P.Indices) :=
  (∀ i x, Sees (intro P i x) (g x) ↔ Sees (intro P i x) (h x)) ∧
  ∀ i x, Sees (good P i x) (g x) ↔ Sees (good P i x) (h x)

theorem preserve (lin : Independent P) {Q : X → P.Term H} {R : X → P.Term Y}
    (ok : Accept P Q)
    (forth : ∀ g, inst Q g → ∃ h, inst R h ∧ Agrees P g h)
    (back : ∀ h, inst R h → ∃ g, inst Q g ∧ Agrees P g h) :
    Accept P R := by
  classical
  intro i
  have test := inst_iff P.R P.xs (intro P i) (lin i).1
  constructor
  · obtain ⟨g,a,t⟩ := (ok i).1
    obtain ⟨h,e,d,_⟩ := forth g a
    exact ⟨h,e,(test h).mpr fun x => (d i x).mp ((test g).mp t x)⟩
  · rintro h e b rfl
    obtain ⟨g,a,d,c⟩ := back _ e
    have m : inst (intro P i) g :=
      (test g).mpr fun x => (d i x).mpr (seen (intro P i x) b)
    obtain ⟨b',f⟩ := m
    obtain ⟨v,k⟩ := (ok i).2 g a b' (funext f)
    apply (inst_iff P.R (P.beta i) (use P i) (lin i).2 b).mpr
    intro y
    by_cases used : ∃ x, occurs y (intro P i x)
    · obtain ⟨x,o⟩ := used
      apply (sees_sub (intro P i x) (use P i) b).mp _ y o
      apply (c i x).mp
      rw [f,funext k,← eval_sub]
      exact seen _ _
    · exact absent P ok i y used _

end JCA.Restricted
