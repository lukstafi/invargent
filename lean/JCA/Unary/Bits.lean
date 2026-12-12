import JCA.Unary.Coordinates

namespace JCA.Unary.Bits
variable {X : Type}

/-- A row of n bits in order of increasing significance. -/
def pack : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, v => decide (v % 2 = 1) :: pack n (v / 2)

def value : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * value bs

@[simp] theorem pack_width (n v : Nat) : (pack n v).length = n := by
  induction n generalizing v <;> simp_all [pack]

theorem exact_value {n v : Nat} (fits : v < 2 ^ n) :
    value (pack n v) = v := by
  induction n generalizing v with
  | zero => simpa [pack,value,eq_comm] using fits
  | succ n ih =>
    have low : v / 2 < 2 ^ n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by simpa [Nat.pow_succ] using fits)
    rw [pack,value,ih low]
    have := Nat.mod_add_div v 2
    simp only [decide_eq_true_eq]
    split <;> omega

theorem value_bound (bs : List Bool) : value bs < 2 ^ bs.length := by
  induction bs with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih =>
    rw [value,List.length_cons,Nat.pow_succ]
    split <;> omega

def encode (n : Nat) (l : X → Nat) : List X → List Bool
  | [] => []
  | x :: xs => pack n (l x) ++ encode n l xs

theorem encoded_length (n : Nat) (l : X → Nat) (xs : List X) :
    (encode n l xs).length = n * xs.length := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih => simp [encode,ih,Nat.mul_succ,Nat.add_comm]

def row (n : Nat) (bs : List Bool) (i : Nat) : Nat :=
  value ((bs.drop (n*i)).take n)

theorem row_bound (n : Nat) (bs : List Bool) (i : Nat) : row n bs i < 2 ^ n :=
  Nat.lt_of_lt_of_le (value_bound _) (Nat.pow_le_pow_right Nat.zero_lt_two (by simp; omega))

theorem row_at {n : Nat} {l : X → Nat} {xs : List X} {x : X} {i : Nat}
    (found : xs[i]? = some x) (fits : l x < 2 ^ n) :
    row n (encode n l xs) i = l x := by
  induction xs generalizing i with
  | nil => simp at found
  | cons y ys ih =>
    cases i with
    | zero =>
      simp at found
      subst y
      have take : ((pack n (l x)) ++ encode n l ys).take n = pack n (l x) := by
        simpa only [pack_width] using
          (List.take_left (l₁ := pack n (l x)) (l₂ := encode n l ys))
      simpa [row,encode,take] using exact_value fits
    | succ i =>
      have drop : ((pack n (l y)) ++ encode n l ys).drop (n*(i+1)) =
          (encode n l ys).drop (n*i) := by
        simpa only [pack_width,Nat.mul_succ,Nat.add_comm] using
          (List.drop_append (l₁ := pack n (l y)) (l₂ := encode n l ys) (n*i))
      unfold row
      rw [encode,drop]
      exact ih (by simpa using found)

end JCA.Unary.Bits
