import JCA.Maximal.Cuts

namespace JCA.Maximal.Example.Ladder
open Pattern

/-- The first implication alone forces equality. The proof uses any
    number of fresh names in the generalization Q. -/
theorem rigid {H : Type} {m : Nat} (Q : Triple H)
    (relevant : ∀ g, inst Q g → Holds (D false) g → Holds (C false) g)
    (above : Above (inst Q) (inst (P m))) :
    Above (inst (P m)) (inst Q) := by
  obtain ⟨σ,h⟩ := (match_iff alphabet ..).mp above
  have hx : (Q 0).sub σ = X m := h 0
  have hy : (Q 1).sub σ = Y m := h 1
  have hz : (Q 2).sub σ = Z := h 2
  have bad (ρ τ : H → Value)
      (eq : (Q 1).eval τ = f a ((Q 0).eval ρ)) (ne : (Q 2).eval τ = b) : False := by
    obtain ⟨θ,e₀,e₁,e₂⟩ := glue hx hy hz ρ τ
    have r := relevant _ ⟨θ,fun _ => rfl⟩ ((premise ..).mpr (by rw [e₁,e₀]; exact eq))
    exact neq (((conclusion ..).mp r).symm.trans (e₂.trans ne))
  rcases x_cases hx with okX | ⟨ρ,cut⟩
  · rcases yz_cases hy hz with okYZ | ⟨d,τ,cut,ne⟩
    · rintro g ⟨θ,e⟩
      obtain ⟨ρ,ex⟩ := okX θ
      obtain ⟨τ,ey,ez⟩ := okYZ θ
      obtain ⟨φ,e₀,e₁,e₂⟩ := glue (m := m) (sub_id (X m)) (sub_id (Y m)) (sub_id Z) ρ τ
      refine ⟨φ,?_⟩
      intro i
      have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases cases3 with rfl | rfl | rfl
      · exact (e _).trans (ex.trans e₀.symm)
      · exact (e _).trans (ey.trans e₁.symm)
      · exact (e _).trans (ez.trans e₂.symm)
    · exfalso
      apply bad (fun u => (σ u).eval (left d)) τ _ ne
      rw [← eval_sub,hx,eval_X,cut]
  · exfalso
    apply bad ρ (fun u => (σ u).eval right)
    · rw [← eval_sub,hy,eval_Y,cut]
    · rw [← eval_sub,hz]; rfl

theorem maximal (m : Nat) : IsMax U D C (inst (P m)) := by
  refine ⟨success m,?_⟩
  intro R ok larger
  obtain ⟨_,Q,rfl⟩ := ok.pattern alphabet
  exact rigid Q (ok.2 false).2 larger

def oneD (_ : Unit) := D false
def oneC (_ : Unit) := C false

theorem single (m : Nat) : IsMax U oneD oneC (inst (P m)) := by
  refine ⟨⟨(success m).1,fun _ => (success m).2 false⟩,?_⟩
  intro R ok larger
  obtain ⟨_,Q,rfl⟩ := ok.pattern alphabet
  exact rigid Q (ok.2 ()).2 larger

end JCA.Maximal.Example.Ladder
