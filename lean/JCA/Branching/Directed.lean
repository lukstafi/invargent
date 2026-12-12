import JCA.Branching.Match

namespace JCA.Branching
open Pattern Binary.Signature
variable {n : Nat} {U : Fin n → Prop} {S J X I : Type} {r : S → Nat}

/-- Each premise equation assigns an input from terms in the earlier
    coordinates. Data, earlier inputs and earlier outputs can all occur. -/
structure Directed (U : Fin n → Prop) (J : Type) where
  lhs : J → Fin n
  input : ∀ j, U (lhs j)
  distinct : ∀ {i j}, lhs i = lhs j → i = j
  rhs : J → Term (Fin n)
  earlier : ∀ j i, occurs i (rhs j) → i < lhs j

namespace Directed
variable (B : Directed U J) {p : Fin n → Pattern r X} (h : Fresh U p)
    {D : Constraint arity (Fin n)} (P : Padding r)

def Lists (D : Constraint arity (Fin n)) :=
  ∀ e, e ∈ D ↔ ∃ j, e = ⟨hole (B.lhs j),B.rhs j⟩

theorem translated (F : Frames arity r) (listed : B.Lists D) (g : Fin n → Tree r) :
    Holds (F.translate D) g ↔ ∀ j, g (B.lhs j) = (F.term (B.rhs j)).eval g := by
  constructor
  · exact fun ok j => ok _ (List.mem_map.mpr ⟨_,(listed _).mpr ⟨j,rfl⟩,rfl⟩)
  · intro ok e he
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp he
    obtain ⟨j,rfl⟩ := (listed a).mp mem
    exact ok j

theorem original (listed : B.Lists D) (g : Fin n → T) :
    Holds D g ↔ ∀ j, g (B.lhs j) = (B.rhs j).eval g := by
  simpa using B.translated (identityFrames arity) listed g

noncomputable def name (j : J) := (h _ (B.input j)).choose

theorem bare (j : J) : p (B.lhs j) = hole (B.name h j) := (h _ (B.input j)).choose_spec.1

theorem later (j : J) (i : Fin n) (lt : i < B.lhs j) :
    ¬ occurs (B.name h j) (p i) := (h _ (B.input j)).choose_spec.2 _ lt

theorem unique {i j : J} (eq : B.name h i = B.name h j) : i = j := by
  apply B.distinct
  rcases (show B.lhs i < B.lhs j ∨ B.lhs i = B.lhs j ∨ B.lhs j < B.lhs i by omega) with lt|e|gt
  · exact (B.later h j _ lt (by rw [B.bare h i,eq]; exact rfl)).elim
  · exact e
  · exact (B.later h i _ gt (by rw [B.bare h j,eq]; exact rfl)).elim

noncomputable def depth (x : X) : Nat := by
  classical
  exact if bound : ∃ j, B.name h j = x then (B.lhs bound.choose).val + 1 else 0

theorem depth_eq (j : J) : B.depth h (B.name h j) = (B.lhs j).val + 1 := by
  have bound : ∃ i, B.name h i = B.name h j := ⟨j,rfl⟩
  simp only [depth,dif_pos bound,B.unique h bound.choose_spec]

theorem bounded (x : X) (i : Fin n) (occ : occurs x (p i)) : B.depth h x ≤ i.val + 1 := by
  unfold depth
  split
  · rename_i bound
    have fixed := bound.choose_spec
    have le : B.lhs bound.choose ≤ i := by
      apply Nat.le_of_not_gt
      intro lt
      exact B.later h _ i lt (fixed.symm ▸ occ)
    omega
  · omega

noncomputable def defs : Definitions r J X where
  name := B.name h
  unique := B.unique h
  rhs j := (P.pad.term (B.rhs j)).sub p
  depth _ := B.depth h
  decreases _ _ j x occ := by
    obtain ⟨i,there,here⟩ := (occurs_sub _ _ _).mp occ
    have lt := B.earlier j i (P.pad.occurs_of_term there)
    have le := B.bounded h x i here
    rw [B.depth_eq h]
    omega

theorem solves (listed : B.Lists D) (ω : X → Tree r) :
    (B.defs h P).Solves ω ↔ Holds (P.pad.translate D) (fun v => (p v).eval ω) := by
  rw [B.translated _ listed]
  simp only [Definitions.Solves,defs,B.bare h,eval,eval_sub]

theorem projected (listed : B.Lists D) (θ : X → T) :
    (B.defs h P).Projected P.unpad θ ↔ Holds D (fun v => (P.unpad.term (p v)).eval θ) := by
  rw [B.original listed]
  simp only [Definitions.Projected,defs,B.bare h,← P.unpad.sub_term,P.roundtrip,eval_sub]
  rfl

include h in
theorem lifts (listed : B.Lists D) (sat : ∃ ω, Holds (P.pad.translate D) (fun v => (p v).eval ω)) :
    P.Lifts D p := by
  intro θ pre
  obtain ⟨ω,next⟩ := sat
  have ok := (B.solves h P listed ω).mpr next
  have projected := (B.projected h P listed θ).mpr pre
  obtain ⟨ρ,sol,eq⟩ := (B.defs h P).lift P.unpad ok projected
    (init := fun x => P.pad.tree (θ x)) (fun x => P.roundtrip_tree _)
  exact ⟨ρ,(B.solves h P listed ρ).mp sol,eq⟩

end Directed

/-- Includes the three-block interpolation family h = sᵢ(data). Different
    rows may bind different sets of inputs, or use input-only equations. -/
theorem Padding.directed_iff (P : Padding r) {D C : I → Constraint arity (Fin n)}
    (ok : ∀ i, Padding.InputsOnly U (D i) ∨
      ∃ (J : Type) (B : Directed U J), B.Lists (D i)) :
    HasPrefixAnswer U (P.rows D) (P.rows C) ↔ HasPrefixAnswer U D C := by
  apply P.prefix_reflect
  intro X p fresh i sat
  rcases ok i with inputs | ⟨J,B,listed⟩
  · exact P.input_lifts inputs fresh
  · exact B.lifts fresh P listed sat

end JCA.Branching
