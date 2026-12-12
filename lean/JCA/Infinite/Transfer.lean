import JCA.Infinite.Agreement
import JCA.RationalReplay.Spec

namespace JCA.Infinite
variable {S X H Q I : Type} {rank : S → Nat}

def Satisfies (D C : Constraint rank X) (R : (X → Tree rank) → Prop) :=
  (∃ v, R v ∧ Holds D v) ∧
    (∀ v, R v → Holds D v → Holds C v)

/-- The public and hidden coordinates of one answer witness use
    the same approximation function for all three sets of tests. -/
theorem row_witness (D C : Constraint rank X) (E : Constraint rank (X ⊕ H))
    (v : X → Tree rank) (b : H → Tree rank) :
    ∃ (u : X → Rational.Tree rank) (a : H → Rational.Tree rank),
      (Holds E (Sum.elim v b) ↔ Rational.Holds E (Sum.elim u a)) ∧
      (Holds D v ↔ Rational.Holds D u) ∧ (Holds C v ↔ Rational.Holds C u) := by
  obtain ⟨es,e⟩ := retains (Sum.elim v b) E
  obtain ⟨ds,d⟩ := retains v D
  obtain ⟨cs,c⟩ := retains v C
  let xs := es ++ (ds ++ cs)
  let f := Tree.approx xs
  have same : Sum.elim (fun i => f (v i)) (fun i => f (b i)) =
      fun i => f (Sum.elim v b i) := by
    funext i; cases i <;> rfl
  refine ⟨fun i => f (v i),fun i => f (b i),?_⟩
  rw [same]
  exact ⟨(e xs (fun _ m => List.mem_append_left _ m)).holds,
    (d xs (fun _ m => List.mem_append_right _ (List.mem_append_left _ m))).holds,
    (c xs (fun _ m => List.mem_append_right _ (List.mem_append_right _ m))).holds⟩

theorem lift_answer (E : Constraint rank (X ⊕ H)) (v : X → Rational.Tree rank)
    (h : Rational.projects E v) : projects E (fun x => Tree.lift (v x)) := by
  obtain ⟨b,ok⟩ := h
  refine ⟨fun i => Tree.lift (b i),?_⟩
  have same : Sum.elim (fun i => Tree.lift (v i)) (fun i => Tree.lift (b i)) =
      fun i => Tree.lift (Sum.elim v b i) := by
    funext i; cases i <;> rfl
  rwa [same,lift_holds]

/-- Fix the candidate equation system. Neither consistency nor
    relevance changes when nonregular infinite trees are admitted. -/
theorem satisfies_iff (D C : Constraint rank X) (E : Constraint rank (X ⊕ H)) :
    Satisfies D C (projects E) ↔ RationalReplay.Satisfies D C (Rational.projects E) := by
  constructor
  · rintro ⟨⟨v,⟨b,h⟩,d⟩,rel⟩
    obtain ⟨u,a,e,pre,_⟩ := row_witness D C E v b
    refine ⟨⟨u,⟨a,e.mp h⟩,pre.mp d⟩,?_⟩
    intro x eq s
    exact (lift_holds C x).mp (rel _ (lift_answer E x eq) ((lift_holds D x).mpr s))
  · rintro ⟨⟨u,eq,d⟩,rel⟩
    refine ⟨⟨_,lift_answer E u eq,(lift_holds D u).mpr d⟩,?_⟩
    rintro v ⟨b,h⟩ s
    obtain ⟨x,a,e,pre,post⟩ := row_witness D C E v b
    exact post.mpr (rel x ⟨a,e.mp h⟩ (pre.mp s))

def HasAnswer (D C : I → Constraint rank X) :=
  ∃ (H : Type) (E : Constraint rank (X ⊕ H)), ∀ i, Satisfies (D i) (C i) (projects E)

/-- The family of rows may even be infinite. The particular finite
    conjunction used as answer is preserved across all rows. -/
theorem hasAnswer_iff (D C : I → Constraint rank X) :
    HasAnswer D C ↔ ∃ (H : Type) (E : Constraint rank (X ⊕ H)),
      ∀ i, RationalReplay.Satisfies (D i) (C i) (Rational.projects E) := by
  simp only [HasAnswer,satisfies_iff]

open RationalReplay (Pin premise)

def Answer (qs : List Q) (l r : Q → Pin rank X) (C D : Constraint rank (Q ⊕ X)) :=
  ∃ (H : Type) (E : Constraint rank ((Q ⊕ X) ⊕ H)),
    Satisfies (premise qs l) C (projects E) ∧ Satisfies (premise qs r) D (projects E)

theorem answer_iff (qs : List Q) (l r : Q → Pin rank X)
    (C D : Constraint rank (Q ⊕ X)) :
    Answer qs l r C D ↔ RationalReplay.Answer qs l r C D := by
  simp only [Answer,RationalReplay.Answer,satisfies_iff]

end JCA.Infinite
