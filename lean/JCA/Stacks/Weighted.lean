import JCA.Stacks.Clock

namespace JCA.Stacks

variable {Q A : Type} (c : Codec A) (M : List (Edge Q A))

/-- A source computation of n stack commands, charged k according to
    the shorter active stack at each push or pop. -/
inductive Weighted : Nat → Nat → Config Q A → Config Q A → Prop
  | refl (x) : Weighted 0 0 x x
  | next {n k x} {e : Edge Q A} {xs ys t : List A} :
      Weighted n k x (atSide e.side e.src xs t) → e ∈ M → e.op.Step xs ys →
      Weighted (n+1) (k+e.op.cost c (c.pack xs) (c.pack ys)) x (atSide e.side e.tgt ys t)

namespace Weighted

variable {c M} {n m k l : Nat} {x y z : Config Q A}

theorem trans (p : Weighted c M n k x y) (q : Weighted c M m l y z) :
    Weighted c M (n+m) (k+l) x z := by
  induction q generalizing n k x with
  | refl => exact p
  | next _ mem act ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc k]
    exact .next (ih p) mem act

theorem low (p : Weighted c M n k x y) : 2*n ≤ k := by
  induction p with
  | refl => simp
  | next _ _ _ ih =>
    rw [Nat.mul_succ]
    exact Nat.add_le_add ih (Op.cost_low ..)

theorem path (p : Weighted c M n k x y) : Path (Step M) n x y := by
  induction p with
  | refl => exact .refl _
  | next _ mem act ih => exact ih.trans (.cons (step mem _ act) (.refl _))

end Weighted

theorem weight {x y n} (p : Path (Step M) n x y) : ∃ k, Weighted c M n k x y := by
  induction p with
  | refl => exact ⟨0,.refl _⟩
  | @cons x y z n h _ ih =>
    obtain ⟨e,m,xs,ys,t,rfl,rfl,act⟩ := h
    obtain ⟨k,q⟩ := ih
    rw [Nat.add_comm]
    exact ⟨_,(Weighted.next (.refl _) m act).trans q⟩

end JCA.Stacks
