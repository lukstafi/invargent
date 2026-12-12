import JCA.GroundPin.Allocate

namespace JCA.GroundPin
open Pattern Partition LinearExamples
variable {S H : Type} {rank : S → Nat}

open Port
variable (A : Alphabet rank) {R : Instance} {f : R.Item → R.Group}
    (ok : R.Balanced f)

abbrev Name (R : Instance) := R.Step ⊕ R.Step

/-- Select the anchor for the first position occupied by the item.
    Every other output in its row uses the same amount of padding. -/
def plan : Port R → Pattern rank (Name R)
  | marker s => hole (.inl s)
  | anchor s => hole (.inr s)
  | start i => hole (.inr (first ok i))
  | unit t => A.build (amount ok t.row) (hole (.inl (slot ok t)))

def low : Name R → Tree rank
  | .inl _ => A.base
  | .inr s => A.spine (target R s)

def top : Name R → Tree rank
  | .inl s => A.spine (mark R s)
  | .inr _ => A.base

theorem realize : inst (plan A ok) (high A R) := by
  refine ⟨top A,?_⟩
  rintro (_|_|_|t) <;> try rfl
  rw [plan,A.eval_build,eval,top,A.tower_spine,height_account]
  rfl

theorem activate : Holds (D A R) (fun x => (plan A ok x).eval (low A)) := by
  apply (premise _ _ _).mpr
  refine ⟨fun _ => rfl,fun t => ?_⟩
  simp only [plan,A.eval_build,eval,low]
  rfl

theorem relevant (v : Port R → Tree rank) (mem : inst (plan A ok) v)
    (d : Holds (D A R) v) : Holds (C A R) v := by
  obtain ⟨ρ,eq⟩ := mem
  obtain ⟨anchors,units⟩ := (premise A R v).mp d
  apply (conclusion A R v).mpr
  intro s
  obtain ⟨t,rfl⟩ := allocated ok s
  have h := (units t).trans (((eq (start t.row)).trans (eq (anchor (first ok t.row))).symm).trans
    (anchors (first ok t.row)))
  rw [eq,plan,A.eval_build] at h
  rw [eq]
  exact A.tower_inj (amount ok t.row) h

theorem forward (yes : R.Feasible) : question A R := by
  obtain ⟨f,h⟩ := yes
  exact (patterns A R).mpr ⟨_,plan A h,
    fun _ => ⟨⟨_,⟨_,fun _ => rfl⟩,activate A h⟩,relevant A h⟩,realize A h⟩

end JCA.GroundPin
