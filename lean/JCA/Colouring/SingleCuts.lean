import JCA.Colouring.SingleDepth

namespace JCA.Colouring.Single
open Pattern
variable {S X R : Type} {rank : S → Nat}
variable {G : Pattern rank R} {β : X → Pattern rank R}

theorem made {g : S} {args : Fin (rank g) → Pattern rank R}
    (ok : Generated G (.node g args)) :
    node g args = G ∨ ∀ i, Generated G (args i) := by
  cases ok with
  | copy => exact .inl rfl
  | make _ _ h => exact .inr h

theorem zero (ok : ∀ x, Generated G (β x)) (p : Mixed rank X R) (h : rigid p = 0) :
    Generated G (fill β p) := by
  induction p with
  | hole z =>
    cases z with
    | inl x => exact ok x
    | inr => contradiction
  | node g args ih =>
    apply Generated.make
    intro i
    apply ih
    apply Nat.eq_zero_of_not_pos
    intro a
    have smaller : rigid (args i) < rigid (.node g args) := child _ args i a
    exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le smaller (Nat.le_of_eq h))

theorem minimum (ok : ∀ x, Generated G (β x)) (p : Mixed rank X R)
    (gen : Generated G (fill β p)) (pos : 0 < rigid p) : depth G ≤ rigid p := by
  induction p with
  | hole z =>
    cases z with
    | inl => contradiction
    | inr => exact lower gen (by exact Nat.zero_lt_one)
  | node g args ih =>
    rcases made gen with eq | all
    · exact Nat.le_of_eq (copied ok (args := args) eq).symm
    · obtain ⟨i,h⟩ := positive _ _ pos
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih i (all i) h) (child _ args i h))

/-- At these cuts the generator must be copied whole. Rigid leaves
    reached without a cut also demand a whole copy, which may fail. -/
def cuts (G : Pattern rank R) : Mixed rank X R → List (Mixed rank X R)
  | .hole (.inl _) => []
  | .hole (.inr r) => [.hole (.inr r)]
  | .node g args =>
    if 0 < rigid (.node g args) ∧ rigid (.node g args) ≤ depth G then [.node g args]
    else (List.ofFn fun i => cuts G (args i)).flatten

theorem force (ok : ∀ x, Generated G (β x)) {g : S}
    {args : Fin (rank g) → Mixed rank X R}
    (pos : 0 < rigid (.node g args)) (short : rigid (.node g args) ≤ depth G)
    (gen : Generated G (fill β (.node g args))) : fill β (.node g args) = G := by
  rcases made gen with eq | all
  · exact eq
  obtain ⟨i,h⟩ := positive _ _ pos
  have smaller : rigid (args i) < depth G := Nat.lt_of_lt_of_le (child _ args i h) short
  exact (Nat.not_le_of_gt smaller (minimum ok _ (all i) h)).elim

theorem descend (ok : ∀ x, Generated G (β x)) {g : S}
    {args : Fin (rank g) → Mixed rank X R}
    (skip : ¬ (0 < rigid (.node g args) ∧ rigid (.node g args) ≤ depth G))
    (gen : Generated G (fill β (.node g args))) (i : Fin (rank g)) :
    Generated G (fill β (args i)) := by
  rcases made gen with eq | all
  · have same := copied ok (args := args) eq
    apply zero ok
    apply Nat.eq_zero_of_not_pos
    intro pos
    exact skip ⟨Nat.lt_trans pos (child _ args i pos),Nat.le_of_eq same⟩
  · exact all i

theorem cuts_iff (ok : ∀ x, Generated G (β x)) (p : Mixed rank X R) :
    Generated G (fill β p) ↔ ∀ q ∈ cuts G p, fill β q = G := by
  induction p with
  | hole z =>
    cases z with
    | inl x =>
      simp only [cuts,List.not_mem_nil,false_implies,implies_true,iff_true]
      exact ok x
    | inr r =>
      simp only [cuts,List.forall_mem_singleton]
      constructor
      · intro h
        change Generated G (hole r) at h
        cases h
        rfl
      · intro eq; rw [eq]; exact .copy
  | node g args ih =>
    rw [cuts]
    split
    · rename_i h
      rw [List.forall_mem_singleton]
      exact ⟨force ok h.1 h.2,fun eq => by rw [eq]; exact .copy⟩
    · rename_i skip
      constructor
      · intro h q mem
        obtain ⟨_,ha,hq⟩ := List.mem_flatten.mp mem
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
        exact (ih i).mp (descend ok skip h i) _ hq
      · intro all
        apply Generated.make
        intro i
        exact (ih i).mpr fun q hq => all q
          (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hq⟩)

end JCA.Colouring.Single
