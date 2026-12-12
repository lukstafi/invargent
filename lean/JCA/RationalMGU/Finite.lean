import JCA.RationalMGU.Equations

namespace JCA.Rational.Presentation
variable {S X H I : Type} {rank : S → Nat} (P : Presentation rank X H I)

/-- Retaining one arbitrary parameter when the old type is inhabited
    lets us extend an assignment even for an empty ground algebra. -/
noncomputable def keep : List H := by
  classical
  exact P.parameters ++ if h : Nonempty H then [Classical.choice h] else []

abbrev Small := {h // h ∈ P.keep}

noncomputable def shrink (h : H) : P.Small := by
  classical
  by_cases m : h ∈ P.keep
  · exact ⟨h,m⟩
  · have some : Nonempty H := ⟨h⟩
    exact ⟨Classical.choice some,by rw [keep,dif_pos some]; exact List.mem_append_right _ (.head _)⟩

theorem shrink_at {i : I} {h : H} (hit : P.nodes i = .inl h) :
    (P.shrink h).val = h := by
  have m : h ∈ P.keep := List.mem_append_left _
    (List.mem_filterMap.mpr ⟨i,P.cover i,by rw [hit]⟩)
  simp [shrink,m]

noncomputable def small : Presentation rank X P.Small I where
  nodes i := Sum.map P.shrink id (P.nodes i)
  root := P.root
  states := P.states
  cover := P.cover

theorem small_iff (v : X → Tree rank) : Inst P.small v ↔ Inst P v := by
  constructor
  · rintro ⟨ρ,z,run,eq⟩
    refine ⟨ρ ∘ P.shrink,z,?_,eq⟩
    intro i
    rw [run i]
    simp only [small]
    cases P.nodes i with
    | inl => rfl
    | inr y => cases y; rfl
  · rintro ⟨ρ,z,run,eq⟩
    refine ⟨fun h => ρ h.val,z,?_,eq⟩
    intro i
    rw [run i]
    simp only [small]
    cases e : P.nodes i with
    | inl h => exact congrArg ρ (P.shrink_at e).symm
    | inr y => cases y; rfl

noncomputable def privateNames :=
  P.keep.attach.map (Sum.inl (β := I)) ++ P.states.map (Sum.inr (α := P.Small))

theorem private_full (b : P.Small ⊕ I) : b ∈ P.privateNames := by
  cases b with
  | inl h => exact List.mem_append_left _ (List.mem_map.mpr ⟨h,List.mem_attach _ h,rfl⟩)
  | inr i => exact List.mem_append_right _ (List.mem_map.mpr ⟨i,P.cover i,rfl⟩)

theorem private_bound : P.privateNames.length ≤ 2 * P.states.length + 1 := by
  have p : P.parameters.length ≤ P.states.length := List.length_filterMap_le ..
  simp only [privateNames,List.length_append,List.length_map,List.length_attach,keep]
  split <;> simp only [List.length_cons,List.length_nil] <;> omega

end JCA.Rational.Presentation

namespace JCA.Rational
variable {S X H I : Type} {rank : S → Nat}

theorem finite_equations (roster : List X) (cover : ∀ x, x ∈ roster)
    (P : Presentation rank X H I) :
    ∃ (B : Type) (bs : List B) (E : Constraint rank (X ⊕ B)),
      (∀ b, b ∈ bs) ∧ bs.length ≤ 2 * P.states.length + 1 ∧
      E.length = roster.length + P.states.length ∧
      ∀ v, projects E v ↔ Inst P v :=
  ⟨_,P.privateNames,Presentation.system roster P.small,P.private_full,P.private_bound,
    Presentation.size _ _,fun v => (Presentation.correct roster P.small cover v).trans
      (P.small_iff v)⟩

end JCA.Rational
