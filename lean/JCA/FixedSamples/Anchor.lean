import JCA.FixedSamples.Generate

namespace JCA.FixedSamples
open LinearExamples Pattern

variable {S X B : Type} {rank : S → Nat}
    (only : ∀ s, rank s = 0)
    (D C : Constraint rank X) (es : Samples rank X B)

def fixed (a : Tree rank) (_ : X) : Pattern rank B := lift a

theorem fixed_iff (a : Tree rank) (g : X → Tree rank) :
    inst (fixed (B := B) a) g ↔ g = fun _ => a := by
  constructor
  · rintro ⟨ρ,eq⟩
    exact funext fun i => (eq i).trans (eval_lift ..)
  · rintro rfl
    exact ⟨fun _ => a,fun _ => (eval_lift ..).symm⟩

/-- A required all-a tuple that satisfies the premise can itself serve
    as the low witness. This argument also works for nonlinear samples. -/
theorem anchored (a : Tree rank) (active : Holds D (fun _ => a))
    (yes : Plain D C (fixed a :: es)) :
    ∃ c : X → Column S es.length, (∀ x, low (c x) = label a) ∧
      Ordinary D C (Generated only c) ∧
      LinearExamples.Covers (fixed a :: es) (Generated only c) := by
  obtain ⟨H,E,good,covers⟩ := yes
  obtain ⟨g,mem,inst⟩ := covers (fixed a) (.head _)
  rw [(fixed_iff ..).mp inst] at mem
  obtain ⟨ys,ok⟩ := Classical.skolem.mp
    (fun i => covers (es.get i) (.tail _ (es.get_mem i)))
  let c := collect (fun _ : X => a) ys
  have keep : ∀ t, Generated only c t → projects E t :=
    least only mem (fun i => (ok i).1)
  have anchor : Generated only c (fun _ => a) :=
    ⟨low,low_fixes,(generate_low only _ _).symm⟩
  refine ⟨c,fun _ => rfl,fun _ =>
    ⟨⟨_,anchor,active⟩,fun t hit => (good ()).2 _ (keep t hit)⟩,?_⟩
  intro e h
  rcases List.mem_cons.mp h with rfl|tail
  · exact ⟨_,anchor,(fixed_iff ..).mpr rfl⟩
  · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp tail
    exact ⟨ys i,⟨high i,high_fixes i,(generate_high only _ _ _).symm⟩,(ok i).2⟩

end JCA.FixedSamples
