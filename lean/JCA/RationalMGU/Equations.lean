import JCA.RationalMGU.Step

namespace JCA.Rational
variable {S X H I : Type} {rank : S → Nat} (roster : List X) (P : Presentation rank X H I)

namespace Presentation

def stateTerm (rank : S → Nat) (X H : Type) (i : I) : Pattern rank (X ⊕ (H ⊕ I)) :=
  .hole (.inr (.inr i))

def instruction (i : I) : Eqn rank (X ⊕ (H ⊕ I)) :=
  ⟨stateTerm rank X H i, match P.nodes i with
   | .inl h => .hole (.inr (.inl h))
   | .inr ⟨f,args⟩ => .node f (fun j => stateTerm rank X H (args j))⟩

/-- One equation per public coordinate and one per state. Guarded
    cycles are written literally using references to the private states. -/
def system : Constraint rank (X ⊕ (H ⊕ I)) :=
  JCA.equations roster (fun x => stateTerm rank X H (P.root x)) ++
    P.states.map P.instruction

theorem size : (system roster P).length = roster.length + P.states.length := by
  simp [system,JCA.equations]

theorem memory (v : X → Tree rank) (b : H ⊕ I → Tree rank) :
    Holds (P.states.map P.instruction) (Sum.elim v b) ↔
      Step P (fun h => b (.inl h)) (fun i => b (.inr i)) := by
  simp only [Holds,List.forall_mem_map,P.cover,true_implies]
  apply forall_congr'
  intro i
  unfold instruction
  cases P.nodes i with
  | inl => rfl
  | inr y => cases y; rfl

theorem correct (cover : ∀ x, x ∈ roster) (v : X → Tree rank) :
    projects (system roster P) v ↔ Inst P v := by
  have split (b : H ⊕ I → Tree rank) :
      Holds (system roster P) (Sum.elim v b) ↔
      (∀ x, v x = b (.inr (P.root x))) ∧
        Step P (fun h => b (.inl h)) (fun i => b (.inr i)) := by
    rw [system,← memory P v b]
    unfold Holds
    rw [List.forall_mem_append]
    exact and_congr (holds_equations cover (fun x => stateTerm rank X H (P.root x)) v b)
      Iff.rfl
  constructor
  · rintro ⟨b,ok⟩
    obtain ⟨eq,h⟩ := (split b).mp ok
    exact ⟨_,_,h,eq⟩
  · rintro ⟨ρ,z,h,eq⟩
    exact ⟨Sum.elim ρ z,(split _).mpr ⟨eq,h⟩⟩

end Presentation

theorem equations_of_present (roster : List X) (cover : ∀ x, x ∈ roster)
    (P : Presentation rank X H I) :
    ∃ E : Constraint rank (X ⊕ (H ⊕ I)), ∀ v, projects E v ↔ Inst P v :=
  ⟨_,Presentation.correct roster P cover⟩

end JCA.Rational
