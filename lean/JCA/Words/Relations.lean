import JCA.Words.Single

namespace JCA.Words
variable {S X H I : Type} {rank : S → Nat}

/-- A semantic answer still requires a presentation by equations. -/
def Solution (D C : I → Constraint rank X) (R : Relation rank X) :=
  (∃ (B : Type) (E : Constraint rank (X ⊕ B)), projects E = R) ∧ Answers D C R

def Maximal (D C : I → Constraint rank X) (R : Relation rank X) :=
  Solution D C R ∧ ∀ T, Solution D C T → (∀ g, R g → T g) → T = R

def Principal (D C : I → Constraint rank X) (R : Relation rank X) :=
  Solution D C R ∧ ∀ T, Solution D C T → ∀ g, T g → R g

namespace Signature
variable (s : Signature rank)

/-- The two marker values range independently over all ground trees. -/
def rep (σ : X → List (Letter rank)) := inst (s.model σ id)

theorem rename (σ : X → List (Letter rank)) {m : Bool → H} (diff : m false ≠ m true) :
    inst (s.model σ m) = s.rep σ := by
  funext g
  apply propext
  constructor
  · rintro ⟨θ,h⟩
    refine ⟨θ ∘ m,fun w => (h w).trans ?_⟩
    cases w <;> simp [model,Pattern.eval]
  · rintro ⟨θ,h⟩
    obtain ⟨ρ,lo,hi⟩ := Row.realize diff (θ false) (θ true)
    have agree (b : Bool) : θ b = ρ (m b) := by cases b; exact lo.symm; exact hi.symm
    refine ⟨ρ,fun w => (h w).trans ?_⟩
    cases w <;> simp [model,Pattern.eval,agree]

theorem witness (σ : X → List (Letter rank)) : ∃ g, s.rep σ g :=
  ⟨Row.values (s.model σ id) (fun _ => s.base),fun _ => s.base,fun _ => rfl⟩

/-- A single common instance fixes every word, by reading the pinned
    auxiliary values and cancelling their common suffix. -/
theorem shared {σ τ : X → List (Letter rank)} {g} (h : s.rep σ g) (k : s.rep τ g) : σ = τ := by
  obtain ⟨θ,h⟩ := h
  obtain ⟨ρ,k⟩ := k
  funext x
  apply right_cancel s.base
  simpa [model] using (h (.aux x false)).symm.trans (k (.aux x false))

theorem rep_inj {σ τ : X → List (Letter rank)} : s.rep σ = s.rep τ ↔ σ = τ := by
  constructor
  · intro eq
    obtain ⟨g,h⟩ := s.witness σ
    exact s.shared h (eq ▸ h)
  · rintro rfl; rfl

end Signature

namespace Batch
variable (b : Batch (Letter rank) X) (s : Signature rank)
    (mono : ∀ a, rank a ≤ 1)

theorem rep_iff (σ : X → List (Letter rank)) :
    Solution (b.D s) (b.C s) (s.rep σ) ↔ Gate.All σ b.gates :=
  ⟨fun h => (b.model_iff s σ (m := id) (by decide)).mp h.2,
    fun h => ⟨⟨_,_,(graph_presents (covers b.cover) (s.model σ id)).eq⟩,
      (b.model_iff s σ (m := id) (by decide)).mpr h⟩⟩

include mono

theorem solutions (R : Relation rank (Wire X)) :
    Solution (b.D s) (b.C s) R ↔ ∃ σ, Gate.All σ b.gates ∧ R = s.rep σ := by
  constructor
  · rintro ⟨⟨B,E,rfl⟩,ok⟩
    obtain ⟨_,sat,_⟩ := (ok b.first).1
    obtain ⟨P,pres⟩ := presents_of_sat sat
    rw [pres.eq] at ok ⊢
    obtain ⟨m,diff,σ,h,rfl⟩ := b.canonical s mono ok
    exact ⟨σ,h,s.rename σ diff⟩
  · rintro ⟨σ,h,rfl⟩
    exact (b.rep_iff s σ).mpr h

theorem disjoint {R T : Relation rank (Wire X)}
    (r : Solution (b.D s) (b.C s) R) (t : Solution (b.D s) (b.C s) T)
    {g} (left : R g) (right : T g) : R = T := by
  obtain ⟨σ,_,rfl⟩ := (b.solutions s mono R).mp r
  obtain ⟨τ,_,rfl⟩ := (b.solutions s mono T).mp t
  exact congrArg s.rep (s.shared left right)

theorem maximal {R : Relation rank (Wire X)} (r : Solution (b.D s) (b.C s) R) :
    Maximal (b.D s) (b.C s) R := by
  obtain ⟨g,h,_⟩ := (r.2 b.first).1
  exact ⟨r,fun _ t sub => b.disjoint s mono t r (sub g h) h⟩

end Batch

theorem Single.solutions_iff (b : Batch (Letter rank) X) (s : Signature rank)
    (R : Relation rank (Wire X)) :
    Solution (D b s) (C b s) R ↔ Solution (b.D s) (b.C s) R := by
  unfold Solution
  apply and_congr_right
  rintro ⟨B,E,rfl⟩
  constructor
  · intro ok
    obtain ⟨_,sat,_⟩ := (ok (.inl (false,false))).1
    obtain ⟨P,pres⟩ := presents_of_sat sat
    rw [pres.eq] at ok ⊢
    exact (pattern_iff b s P).mp ok
  · intro ok
    obtain ⟨_,sat,_⟩ := (ok b.first).1
    obtain ⟨P,pres⟩ := presents_of_sat sat
    rw [pres.eq] at ok ⊢
    exact (pattern_iff b s P).mpr ok

end JCA.Words
