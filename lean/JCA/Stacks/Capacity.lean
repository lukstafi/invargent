import JCA.Stacks.Action

namespace JCA.Stacks

theorem Block.below {b : Nat} (pos : 0 < b) (d : Fin (b+1)) (p : Block.Phase b) (a t : Nat) :
    a ≤ Block.value d p a t ∧ t ≤ Block.value d p a t + (match p with
      | .add _ => t
      | _ => 0) := by
  have h := Nat.mul_le_mul_right (a+t) pos
  have g := Nat.mul_le_mul_right t pos
  rw [Nat.one_mul] at h g
  cases p <;> simp only [Block.value] <;> omega

/-- The addition phases no longer use C. Their incoming zero test
    propagates the bound even when the block is traversed backwards. -/
theorem Block.capacity {b : Nat} (pos : 0 < b) {d : Fin (b+1)} {x y}
    (h : Counter.Step (Block.core d) x y) :
    x.c ≤ Block.energy d x ↔ y.c ≤ Block.energy d y := by
  have eq := (Block.preserves h).2
  have bx := (Block.below pos d x.state x.a x.c).2
  have by' := (Block.below pos d y.state y.a y.c).2
  obtain ⟨e,m,step⟩ := h
  simp only [Block.core,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at m
  rcases m with ((rfl|rfl|rfl|rfl|rfl)|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
  all_goals
    simp only [Block.rise,Counter.Edge.Step,Counter.Move.Step] at step
    obtain ⟨s,f,_,_,hz⟩ := step
    simp only [Block.energy,s,f] at eq bx by' ⊢
    omega

namespace Op
variable {A : Type} (c : Codec A) (op : Op A)

theorem active_le (p : Block.Phase c.base) (a t : Nat) : a ≤ op.pending c p a t := by
  cases op with
  | push x | pop x => exact (Block.below c.positive (token c x) p a t).1
  | empty | stay => exact Nat.le_refl _

theorem capacity {x y} (h : Counter.Step (op.rules c) x y)
    (le : x.c ≤ op.pending c x.state x.a x.c) :
    y.c ≤ op.pending c y.state y.a y.c := by
  cases op with
  | empty | stay => simp [rules,Counter.Step] at h
  | push x => exact (Block.capacity c.positive (d := token c x) h).mp le
  | pop x => exact (Block.capacity c.positive (d := token c x) (Block.reverse_step.mp h)).mpr le

end Op
end JCA.Stacks
