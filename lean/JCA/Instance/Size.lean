import JCA.Instance.RowSize

namespace JCA.Binary
open Graph

/-- The list of roots to store in the output graph. -/
def roots {V : Type} (rows : Bool → Row V) : List (Bin V) :=
  [false,true].flatMap fun b =>
    ((rows b).premise ++ (rows b).conclusion).flatMap fun e => [e.1,e.2]

theorem in_roots {V : Type} (rows : Bool → Row V) (b : Bool) (e : Eqn V)
    (h : e ∈ (rows b).premise ∨ e ∈ (rows b).conclusion) :
    e.1 ∈ roots rows ∧ e.2 ∈ roots rows := by
  have mem : b ∈ [false,true] := by cases b <;> simp
  constructor <;> exact List.mem_flatMap.mpr ⟨b,mem,
    List.mem_flatMap.mpr ⟨e,List.mem_append.mpr h,by simp⟩⟩

namespace Problem.Index

/-- Per packed side, at most the number of slots times the cost of
    a template plus one list cell. -/
def packedBound (n : Nat) := 1 + slotBound n * (sideBound n + 5)

/-- A quartic polynomial in the input bound. There are eight packed
    roots across both rows. -/
def graphBound (n : Nat) := n * nodeBound n + 8 * packedBound n

private theorem bundle_bound {V : Type} {n : Nat} (base : List (Bin V))
    (xs : List (Eqn V)) (len : xs.length ≤ slotBound n)
    (h : ∀ e ∈ xs, cost base e.1 ≤ sideBound n ∧ cost base e.2 ≤ sideBound n) :
    cost base (bundle xs).1 ≤ packedBound n ∧ cost base (bundle xs).2 ≤ packedBound n := by
  have side (pick : Eqn V → Bin V) (ok : ∀ e ∈ xs, cost base (pick e) ≤ sideBound n) :
      cost base (BinaryJCA.OneConstant.pack (xs.map pick)) ≤ packedBound n := by
    apply Nat.le_trans (pack_cost _ _ (sideBound n) ?_)
    · rw [List.length_map]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _
    · intro t mem
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
      exact Nat.le_trans (extra_le _ _) (ok e he)
  exact ⟨side Prod.fst (fun e he => (h e he).1), side Prod.snd (fun e he => (h e he).2)⟩

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H} {E : R.Index} {n : Nat}
    [DecidableEq I]

theorem root_count (E : R.Index) : (roots E.reduce).length = 8 := rfl

namespace Input
variable (B : E.Input n)

theorem packed_cost (b : Bool) (e : Eqn R.Var)
    (h : e ∈ (E.reduce b).premise ++ (E.reduce b).conclusion) :
    cost B.shared e.1 ≤ packedBound n ∧ cost B.shared e.2 ≤ packedBound n := by
  rcases List.mem_append.mp h with pre | post
  · cases List.mem_singleton.mp pre
    apply bundle_bound
    · simpa [equations] using B.slots_length
    · intro t mem
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
      exact B.premise_cost b s
  · cases List.mem_singleton.mp post
    apply bundle_bound
    · simpa [equations] using Nat.le_trans B.goals slotBound_ge
    · intro t mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      exact B.conclusion_cost b i

theorem root_cost (t : Bin R.Var) (mem : t ∈ roots E.reduce) :
    cost B.shared t ≤ packedBound n := by
  obtain ⟨b,_,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨e,he,sides⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at sides
  rcases sides with rfl | rfl
  · exact (B.packed_cost _ _ he).1
  · exact (B.packed_cost _ _ he).2

include B in
/-- One graph stores all the terms of both serialized implications. -/
theorem polynomial :
    ∃ nodes, Contains nodes (roots E.reduce) ∧ nodes.length ≤ graphBound n := by
  obtain ⟨nodes,h,length⟩ := graph_bound B.shared (roots E.reduce) B.shared_cost B.root_cost
  rw [root_count] at length
  exact ⟨nodes,h,Nat.le_trans length
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ B.shared_length) _)⟩

end Input
end Problem.Index
end JCA.Binary
