import JCA.Unary.Lengths

namespace JCA.Unary.Small
variable {A X : Type} {l : X → Nat} {M t u : Nat}

/-- Round a fraction of a solution down, coordinate by coordinate. -/
def cut (l : X → Nat) (M t : Nat) (x : X) := t * l x / M

theorem monotone (lt : t ≤ u) (x : X) : cut l M t x ≤ cut l M u x := by
  by_cases pos : 0 < M
  · apply (Nat.le_div_iff_mul_le pos).mpr
    exact Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_right (l x) lt)
  · have : M = 0 := by omega
    simp [this,cut]

theorem last (pos : 0 < M) (x : X) : cut l M M x = l x := by
  rw [cut,Nat.mul_comm,Nat.mul_div_cancel _ pos]

theorem full (x : X) (pos : 0 < l x) : cut l (l x) t x = t :=
  Nat.mul_div_cancel t pos

def literals : Expr A X → Nat
  | [] => 0
  | .inl _ :: w => literals w + 1
  | .inr _ :: w => literals w

def variables : Expr A X → Nat
  | [] => 0
  | .inl _ :: w => variables w
  | .inr _ :: w => variables w + 1

theorem partition (w : Expr A X) : literals w + variables w = w.length := by
  induction w with
  | nil => rfl
  | cons z w ih => cases z <;> simp only [literals,variables,List.length_cons] <;> omega

/-- Letters contribute a nonnegative rounding error. Unknowns contribute
    a nonpositive error. Count the two kinds separately. -/
theorem error (l : X → Nat) (pos : 0 < M) (time : t ≤ M) (w : Expr A X) :
    M * length (cut l M t) w ≤ t * length l w + M * literals w ∧
    t * length l w ≤ M * length (cut l M t) w + M * variables w := by
  induction w with
  | nil => simp [length]
  | cons z w ih =>
    cases z with
    | inl =>
      simp only [length,literals,variables,Nat.mul_add,Nat.mul_one]
      omega
    | inr x =>
      have h := Nat.mod_add_div (t * l x) M
      have r := Nat.mod_lt (t * l x) pos
      change _ + M * cut l M t x = _ at h
      simp only [length,literals,variables,Nat.mul_add,Nat.mul_one]
      omega

theorem deviation (pos : 0 < M) (time : t ≤ M) {a b : Expr A X}
    (eq : length l a = length l b) :
    length (cut l M t) a ≤ length (cut l M t) b + variables b + literals a := by
  have up := (error l pos time a).1
  have down := (error l pos time b).2
  rw [eq] at up
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add,Nat.mul_add]
  omega

end JCA.Unary.Small
