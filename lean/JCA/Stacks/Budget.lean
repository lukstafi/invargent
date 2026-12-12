import JCA.Stacks.Weighted

namespace JCA.Stacks

/-- A single active stack grows by at most one letter per step.
    With radix one there are no push or pop commands. -/
def ceiling (b h : Nat) : Nat := if b = 1 then 2 else (b+3)*b^h

def budget (b h : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => budget b h n + ceiling b (h+n)

theorem budget_one (h n : Nat) : budget 1 h n = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [budget,ceiling,ih,Nat.mul_succ]

private theorem grow {b : Nat} (pos : 0 < b) (n : Nat) :
    (b-1)*b^n + b^n = b^(n+1) := by
  rw [Nat.pow_succ',← Nat.succ_mul]
  rw [show (b-1).succ = b by omega]

theorem geometric {b : Nat} (pos : 0 < b) (h n : Nat) :
    (b-1)*budget b h n = (b+3)*(b^(h+n) - b^h) := by
  induction n with
  | zero => simp [budget]
  | succ n ih =>
    by_cases eq : b = 1
    · simp [eq]
    rw [budget,ceiling,if_neg eq,Nat.mul_add,ih,Nat.mul_left_comm (b-1),← Nat.mul_add]
    have inc := Nat.pow_le_pow_right pos (Nat.le_add_right h n)
    have := grow pos (h+n)
    congr 1
    rw [← Nat.add_assoc h n 1]
    omega

theorem budget_bound {b : Nat} (large : 1 < b) (h n : Nat) :
    budget b h n ≤ 5*(b^(h+n) - b^h) := by
  apply Nat.le_of_mul_le_mul_left (c := b-1) _ (by omega)
  rw [geometric (by omega),← Nat.mul_assoc (b-1)]
  exact Nat.mul_le_mul_right _ (by omega)

theorem budget_two (h n : Nat) : budget 2 h n = 5*(2^(h+n) - 2^h) := by
  simpa using geometric (b := 2) (by decide) h n

variable {Q A : Type}

def Config.height (x : Config Q A) := max x.left.length x.right.length

theorem height_side (side : Bool) (q : Q) (xs ys : List A) :
    (atSide side q xs ys).height = max xs.length ys.length := by
  cases side
  · rfl
  · exact Nat.max_comm _ _

theorem op_height {op : Op A} {xs ys} (act : op.Step xs ys) :
    ys.length ≤ xs.length+1 := by
  cases op <;> simp only [Op.Step] at act
  all_goals simp [act] <;> omega

theorem growth {M : List (Edge Q A)} {x y} (h : Step M x y) :
    y.height ≤ x.height+1 := by
  obtain ⟨e,_,xs,ys,t,rfl,rfl,act⟩ := h
  rw [height_side,height_side]
  have := op_height act
  omega

theorem height {M : List (Edge Q A)} {x y n} (p : Path (Step M) n x y) :
    y.height ≤ x.height+n := by
  induction p with
  | refl => exact Nat.le_refl _
  | cons s _ ih => have := growth s; omega

end JCA.Stacks
