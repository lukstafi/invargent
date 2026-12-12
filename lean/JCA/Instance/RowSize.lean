import JCA.Instance.SourceSize

namespace JCA.Binary.Problem.Index
open Graph BinaryJCA.OneConstant

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H} {n : Nat}

theorem both_length {X : Type} (xs : Cover X) :
    xs.both.items.length = 2 * xs.items.length := by
  unfold Cover.both
  simp only
  induction xs.items with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp; omega

theorem uses_length (E : R.Index) (i : I) : (E.uses i).items.length ≤ 1 + 2 * L.m := by
  have small (k : Nat) (_ : k ∈ List.range L.m) : (E.hypotheses i k).length ≤ 2 := by
    unfold hypotheses
    split <;> simp
  have h := length_flatMap _ _ _ small
  rw [List.length_range] at h
  simp only [uses,List.length_cons]
  omega

def slotBound (n : Nat) := 2 * (n * (1 + 2*n))

theorem slotBound_ge : n ≤ slotBound n := by
  unfold slotBound
  have h := Nat.mul_le_mul_left n (show 1 ≤ 1+2*n by omega)
  rw [Nat.mul_one] at h
  omega

/-- Either side of any one equation, before packing. -/
def sideBound (n : Nat) := nodeBound n + 30*n + 38

namespace Input
variable {E : R.Index} (B : E.Input n)

include B in
theorem coords_length : E.coords.items.length ≤ 3*n := by
  have d := B.data
  have g := B.goals
  rw [coords, Cover.sum]
  simp only [List.length_append, List.length_map,both_length]
  omega

include B in
theorem slots_length : E.slots.items.length ≤ slotBound n := by
  have all := length_flatMap E.goals.items
    (fun i => (E.uses i).items.map (Sigma.mk i)) (1 + 2 * L.m)
    (by intro i _; rw [List.length_map]; exact uses_length E i)
  have bound : E.edges.items.length ≤ n * (1+2*n) := by
    have := Nat.le_trans L.room B.tags
    exact Nat.le_trans all (Nat.mul_le_mul B.goals (by omega))
  rw [slots]
  simp only [List.length_map, both_length]
  exact Nat.mul_le_mul_left 2 bound

include B in
theorem variables_length : E.variables.items.length ≤ 3*n + slotBound n := by
  rw [variables, Cover.sum]
  simp only [List.length_append,List.length_map]
  exact Nat.add_le_add B.coords_length B.slots_length

theorem payload_cost (i : I) :
    cost B.shared (pack ((E.protectedList i).map R.symbolic.coord)) ≤ 1 + 18*n := by
  have len := Nat.le_trans (List.length_filter_le (keep R i) E.coords.items) B.coords_length
  have bound := pack_cost B.shared ((E.protectedList i).map R.symbolic.coord) 1
    (by
      intro t h
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
      exact Nat.le_trans (extra_le _ _) (Nat.le_refl _))
  rw [List.length_map] at bound
  change (E.protectedList i).length ≤ 3*n at len
  omega

theorem conclusion_cost (row : Bool) (i : I) :
    cost B.shared (R.conclusionEq row i).1 ≤ sideBound n ∧
    cost B.shared (R.conclusionEq row i).2 ≤ sideBound n := by
  have small : 1 ≤ sideBound n := by unfold sideBound; omega
  refine ⟨small,?_⟩
  simp only [conclusionEq]
  split
  · exact Nat.le_trans (B.cell_cost (B.lhs i) i (Nat.zero_le _) (Nat.le_refl _))
      (by unfold sideBound; omega)
  · exact small

variable [DecidableEq I]

private theorem raw_label (i : Nat) : nodes (label i : Raw) = 4*i+5 := by
  induction i <;> simp [label,generator,nodes, *] <;> omega

theorem identifier_cost (e : R.Edge) :
    cost B.shared (constTree (E.identifier e)) ≤ 8*n + 15 := by
  apply Nat.le_trans (lift_cost _ _)
  have goal := Nat.lt_of_lt_of_le (E.goals.number_lt e.1) B.goals
  have tag := Nat.lt_of_lt_of_le e.2.lt (Nat.le_trans L.room B.tags)
  unfold identifier
  split <;> simp only [nodes,raw_label,generator] <;> omega

theorem marker_cost (s : R.Slot) : cost B.shared (E.plan.openMark R.symbolic s) ≤ 26*n+23 := by
  unfold Plan.openMark
  apply Nat.le_trans (mark_cost _ _ _)
  change cost B.shared (constTree (E.identifier s.edgeId)) +
    cost B.shared (pack ((E.protectedList s.owner).map R.symbolic.coord)) + 7 ≤ _
  have := B.identifier_cost s.edgeId
  have := B.payload_cost s.owner
  omega

theorem premise_cost (row : Bool) (s : R.Slot) :
    cost B.shared (E.plan.premiseEq row s).1 ≤ sideBound n ∧
    cost B.shared (E.plan.premiseEq row s).2 ≤ sideBound n := by
  have small : 1 ≤ sideBound n := by unfold sideBound; omega
  refine ⟨small,?_⟩
  simp only [Plan.premiseEq, Plan.openValue]
  split
  · exact small
  have tag := Nat.lt_of_lt_of_le s.edge.lt (Nat.le_trans L.room B.tags)
  have := B.marker_cost s
  have := B.tail_cost s.edge
  unfold sideBound
  split
  · apply Nat.le_trans (patch_cost _ _ _ _)
    omega
  · omega

end Input
end JCA.Binary.Problem.Index
