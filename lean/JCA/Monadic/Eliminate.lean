import JCA.Monadic.Align

namespace JCA.Monadic
variable {A C H : Type} {a b : Term A C H} {d c : Rows A C H}

theorem swap :
    Valid ((a,b)::d) c ↔ Valid ((b,a)::d) c := by
  have sym (θ) : a.value θ = b.value θ ↔ b.value θ = a.value θ := eq_comm
  simp only [Valid,cons_iff,sym]

theorem cancel (same : a.leaf = b.leaf) :
    Valid ((a,b)::d) c ↔ a.word = b.word ∧ Valid d c := by
  simp only [Valid,cons_iff,Term.value,same,same_end]
  exact ⟨fun ⟨⟨θ,eq,one⟩,all⟩ => ⟨eq,⟨θ,one⟩,fun ρ h => all ρ ⟨eq,h⟩⟩,
    fun ⟨eq,⟨θ,one⟩,all⟩ => ⟨⟨θ,eq,one⟩,fun ρ h => all ρ h.2⟩⟩

variable [DecidableEq H]

/-- Eliminating the first equation preserves the relevance condition,
    including at every other instantiation of the parameters. -/
theorem eliminate {x : H} (param : a.leaf = .inr x) (miss : b.leaf ≠ .inr x)
    {u} (gap : b.word = a.word ++ u) :
    Valid ((a,b)::d) c ↔ Valid (bound x u b.leaf d) (bound x u b.leaf c) := by
  have factors (θ : H → Ground A C) :
      holds ((a,b)::d) θ ↔ ∃ ρ, extend ρ x u b.leaf = θ ∧ holds d θ := by
    rw [cons_iff,binding_iff param gap,← extend_iff miss,exists_and_right]
  have direct (ρ) (ok : holds (bound x u b.leaf d) ρ) :
      holds ((a,b)::d) (extend ρ x u b.leaf) :=
    (factors _).mpr ⟨ρ,rfl,(bound_iff ..).mp ok⟩
  constructor
  · rintro ⟨⟨θ,sat⟩,all⟩
    obtain ⟨ρ,rfl,h⟩ := (factors θ).mp sat
    exact ⟨⟨ρ,(bound_iff ..).mpr h⟩,fun η ok => (bound_iff ..).mpr (all _ (direct η ok))⟩
  · rintro ⟨⟨ρ,sat⟩,all⟩
    refine ⟨⟨_,direct ρ sat⟩,fun θ ok => ?_⟩
    obtain ⟨η,rfl,h⟩ := (factors θ).mp ok
    exact (bound_iff ..).mp (all η ((bound_iff ..).mpr h))

def Oriented (a b : Term A C H) (d c : Rows A C H) :=
  ∃ x u, a.leaf = .inr x ∧ b.word = a.word ++ u ∧
    Valid (bound x u b.leaf d) (bound x u b.leaf c)

theorem split (diff : a.leaf ≠ b.leaf) :
    Valid ((a,b)::d) c ↔ Oriented a b d c ∨ Oriented b a d c := by
  have one (l r : Term A C H) (ne : l.leaf ≠ r.leaf) :
      Oriented l r d c ↔ CanBind l r ∧ Valid ((l,r)::d) c := by
    constructor
    · rintro ⟨x,u,hx,tail,ok⟩
      exact ⟨⟨⟨x,hx⟩,u,tail⟩,(eliminate hx (hx ▸ Ne.symm ne) tail).mpr ok⟩
    · rintro ⟨⟨⟨x,hx⟩,u,tail⟩,ok⟩
      exact ⟨x,u,hx,tail,(eliminate hx (hx ▸ Ne.symm ne) tail).mp ok⟩
  rw [one _ _ diff,one _ _ (Ne.symm diff),← swap (a := a) (b := b),← or_and_right]
  refine ⟨fun yes => ⟨?_,yes⟩,And.right⟩
  obtain ⟨θ,h⟩ := yes.1
  exact align (cons_iff.mp h).1 diff

end JCA.Monadic
