import InvarGenT.Lattice.Models

namespace InvarGenT.Lattice
variable {p : Order}

theorem DL.below_sup (d : DL) (g : Nat → d.V) {j : Nat} {js : List Nat}
    (m : j ∈ js) : d.le (g j) (d.sup g js) := by
  induction js with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp m with rfl | h
    · exact d.joinL ..
    · exact d.trans (ih h) (d.joinR ..)

namespace Model
variable (a : Model p)

def missing (p : Order) (i : Nat) :=
  (List.range p.k).filter fun j => !(p.le i j)

theorem mem_missing {i j : Nat} :
    j ∈ missing p i ↔ j < p.k ∧ ¬p.le i j := by simp [missing]

/-- One Boolean point per declared generator. -/
theorem principal (negative : a.Negative) (i : Fin p.k) (xs : List a.d.V) :
    ∃ c : a.d.Cut, (∀ x ∈ xs, c.Decides x) ∧
      ∀ j < p.k, c.point (a.g j) = p.le i j := by
  have no : ¬a.d.le (a.g i) (a.d.sup a.g (missing p i)) := by
    intro h
    obtain ⟨j,mem,yes⟩ := negative i i.isLt (missing p i)
      (fun _ m => (mem_missing.mp m).1) h
    exact (mem_missing.mp mem).2 yes
  let start : a.d.Cut := ⟨_,_,no⟩
  obtain ⟨c,step,dec⟩ := start.refine_list xs
  refine ⟨c,dec,fun j hj => ?_⟩
  rw [Bool.eq_iff_iff,DL.Cut.point_iff]
  constructor
  · intro h
    apply Classical.byContradiction
    intro miss
    exact c.gap (a.d.trans h (a.d.trans (a.d.below_sup a.g
      (mem_missing.mpr ⟨hj,miss⟩)) step.2))
  · exact fun h => a.d.trans step.1 (a.order _ i.isLt j hj h)

/-- The arbitrary up-set lives in the extra bit. Its truth values need
    only respect declared comparisons. -/
noncomputable def world (c : a.d.Cut) : p.World where
  val := bits p.k (fun i => c.point (a.g i))
  property := by
    intro i j h
    simp only [read_bits i.isLt,read_bits j.isLt]
    exact c.mono (a.order _ i.isLt _ j.isLt h)

theorem select (xs : List a.d.V) {x y : a.d.V} (gap : ¬a.d.le x y) :
    ∃ c : a.d.Cut, (∀ z ∈ xs, c.Decides z) ∧ c.point x ∧ ¬c.point y := by
  let start : a.d.Cut := ⟨x,y,gap⟩
  obtain ⟨c,e,h⟩ := start.refine_list xs
  exact ⟨c,h,(c.point_iff _).mpr e.1,fun hit =>
    c.gap (a.d.trans ((c.point_iff _).mp hit) e.2)⟩

theorem some_cut (xs : List a.d.V) : ∃ c : a.d.Cut, ∀ z ∈ xs, c.Decides z := by
  obtain ⟨c,h,_⟩ := a.select xs a.d.strict
  exact ⟨c,h⟩

end Model
end InvarGenT.Lattice
