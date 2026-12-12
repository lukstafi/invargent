import JCA.Stacks.Block

namespace JCA.Stacks.Block
open Phase
variable {b : Nat} (d : Fin (b+1))

theorem rises (f : Fin (b+1) → Phase b) (h : ∀ i, rise f i ∈ core d)
    (k : Nat) (le : k ≤ b) (a q c : Nat) :
    Counter.Run (core d) ⟨f ⟨k,Nat.lt_succ_of_le le⟩,a,q,c⟩ ⟨f 0,a+k,q,c⟩ := by
  induction k generalizing a with
  | zero => exact .refl _
  | succ k ih =>
    have prev := ih (Nat.le_of_succ_le le) (a+1)
    rw [show a+1+k = a+k.succ by omega] at prev
    refine .cons ?_ prev
    exact ⟨_,h ⟨k,Nat.lt_of_succ_le le⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem drainRun (a q c : Nat) :
    Counter.Run (core d) ⟨drain,a,q,c⟩ ⟨scale,0,q,c+a⟩ := by
  induction a generalizing c with
  | zero =>
    refine .cons ?_ (.refl _)
    exact ⟨⟨drain,scale,.zero,.stay,.stay⟩,by simp [core],rfl,rfl,⟨rfl,rfl⟩,rfl,rfl⟩
  | succ a ih =>
    have prev := ih (c+1)
    rw [show c+1+a = c+a.succ by omega] at prev
    refine .cons ?_ prev
    exact ⟨⟨drain,drain,.dec,.stay,.inc⟩,by simp [core],rfl,rfl,rfl,rfl,rfl⟩

theorem multiply (a q c : Nat) :
    Counter.Run (core d) ⟨scale,a,q,c⟩ ⟨scale,a+b*c,q,0⟩ := by
  induction c generalizing a with
  | zero => exact .refl _
  | succ c ih =>
    have step := rises d pump (fun i => by
      simp only [core,List.mem_append]
      exact .inl (.inr (List.mem_map.mpr ⟨i,by simp [List.finRange],rfl⟩))) b (Nat.le_refl _) a q c
    have prev := ih (a+b)
    rw [show a+b+b*c = a+b*c.succ by rw [Nat.mul_succ]; omega] at prev
    refine .cons ?_ (step.trans (.cons ?_ prev))
    · exact ⟨⟨scale,pump (Fin.last b),.stay,.stay,.dec⟩,by simp [core],rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨⟨pump 0,scale,.stay,.stay,.stay⟩,by simp [core],rfl,rfl,rfl,rfl,rfl⟩

theorem push (a q : Nat) :
    Counter.Run (core d) ⟨drain,a,q,0⟩ ⟨add 0,b*a+d.val,q,0⟩ := by
  have start := drainRun d a q 0
  rw [Nat.zero_add] at start
  have mid := multiply d 0 q a
  rw [Nat.zero_add] at mid
  have last := rises d add (fun j => by
    simp only [core,List.mem_append]
    exact .inr (List.mem_map.mpr ⟨j,by simp [List.finRange],rfl⟩)) d.val
      (Nat.le_of_lt_succ d.isLt) (b*a) q 0
  refine (start.trans mid).trans (.cons ?_ last)
  exact ⟨⟨scale,add d,.stay,.stay,.zero⟩,by simp [core],rfl,rfl,rfl,rfl,⟨rfl,rfl⟩⟩

end JCA.Stacks.Block
