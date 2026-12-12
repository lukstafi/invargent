import JCA.FixedSamples.Anchor
import JCA.FixedSamples.Space

namespace JCA.FixedSamples
open Programs LinearExamples

variable {S X B I : Type} {rank : S → Nat}

def Distinguished (R : Relation rank X) (input : I → X) (a : Tree rank) :=
  (∀ i, ∃ g, R g ∧ g (input i) ≠ a) ∧
    ∀ i j, i ≠ j → ∃ g, R g ∧ g (input i) ≠ g (input j)

def Requires (D C : Constraint rank X) (es : Samples rank X B)
    (input : I → X) (a : Tree rank) :=
  ∀ (H : Type) (E : Constraint rank (X ⊕ H)), Ordinary D C (projects E) →
    LinearExamples.Covers es (projects E) → Distinguished (projects E) input a

variable [DecidableEq S] (only : ∀ s, rank s = 0) (ss : Roster S)
    (names : Roster I) (input : I → X) (a : Tree rank)
attribute [local instance] tupleEq

/-- One word of length m over the constants per distinguished input,
    plus the all-a word for the constant itself. -/
theorem column_count {m : Nat} {c : X → Column S m} (anchor : ∀ x, low (c x) = label a)
    (dist : Distinguished (Generated only c) input a) :
    names.items.length + 1 ≤ ss.items.length ^ m := by
  let code := fun i => (c (input i)).2
  let zero : Fin m → S := fun _ => label a
  have apart (i) : code i ≠ zero := by
    intro eq
    obtain ⟨g,⟨f,fix,rfl⟩,ne⟩ := dist.1 i
    have same : c (input i) = diagonal (label a) := Prod.ext (anchor _) eq
    apply ne
    exact (label_eq only).mp ((congrArg f same).trans (fix _))
  have unique {i j} (ne : i ≠ j) : code i ≠ code j := by
    intro eq
    obtain ⟨g,⟨f,_,rfl⟩,bad⟩ := dist.2 i j ne
    have same : c (input i) = c (input j) := Prod.ext ((anchor _).trans (anchor _).symm) eq
    exact bad ((label_eq only).mp (congrArg f same))
  have nd : (zero :: names.items.map code).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_,List.pairwise_map.mpr (List.Pairwise.imp (fun ne => unique ne) names.unique)⟩
    intro mem
    obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
    exact apart i eq
  have bound := Decision.minimal nd (fun v _ => (tuples (space ss) m).complete v)
  simpa [space] using bound

include only in
/-- In the plain constants-only fragment of the Round 36 construction,
    forcing t distinct, varying inputs requires at least enough extra
    samples to encode t nonzero words. -/
theorem sample_lower (xs : Roster X) (D C : Constraint rank X) (es : Samples rank X B)
    (active : Holds D (fun _ => a)) (yes : Plain D C (fixed a :: es))
    (req : Requires D C (fixed a :: es) input a) :
    names.items.length + 1 ≤ ss.items.length ^ es.length := by
  obtain ⟨c,anchor,ordinary,cover⟩ := anchored only D C es a active yes
  have eq := answer_exact only xs.complete c
  have dist := req _ _ (eq.symm ▸ ordinary) (eq.symm ▸ cover)
  rw [eq] at dist
  exact column_count only ss names input a anchor dist

end JCA.FixedSamples
