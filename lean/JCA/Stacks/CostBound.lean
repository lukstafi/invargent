import JCA.Stacks.Budget

namespace JCA.Stacks

variable {Q A : Type} (c : Codec A)

theorem Codec.under {xs : List A} {h : Nat} (len : xs.length ≤ h) :
    c.pack xs < c.base^h :=
  Nat.lt_of_lt_of_le (c.bound xs) (Nat.pow_le_pow_right c.positive len)

theorem ceiling_low (h : Nat) : 2 ≤ ceiling c.base h := by
  by_cases eq : c.base = 1
  · simp [ceiling,eq]
  rw [ceiling,if_neg eq]
  have := Nat.le_mul_of_pos_right (c.base+3) (Nat.pow_pos (n := h) c.positive)
  omega

theorem digit_cost (a : A) {h m : Nat} (lt : m < c.base^h) :
    (c.base+3)*m + 4 + c.digit a ≤ ceiling c.base h := by
  have := c.small a
  have := c.nonzero a
  have step := Nat.mul_le_mul_left (c.base+3) lt
  rw [Nat.mul_succ] at step
  rw [ceiling,if_neg (by omega)]
  omega

theorem Op.bound {op : Op A} {xs ys} (act : op.Step xs ys) {h} (len : xs.length ≤ h) :
    op.cost c (c.pack xs) (c.pack ys) ≤ ceiling c.base h := by
  cases op with
  | stay | empty => exact ceiling_low c h
  | push a => exact digit_cost c a (c.under len)
  | pop a =>
    obtain rfl : xs = a::ys := act
    exact digit_cost c a (c.under (Nat.le_of_succ_le len))

variable {c} {M : List (Edge Q A)} {n k : Nat} {x y : Config Q A}

theorem Weighted.high (p : Weighted c M n k x y) : k ≤ budget c.base x.height n := by
  induction p with
  | refl => exact Nat.le_refl _
  | next path _ act ih =>
    have h := height path.path
    rw [height_side] at h
    rw [budget]
    exact Nat.add_le_add ih (Op.bound c act (Nat.max_le.mp h).1)

end JCA.Stacks
