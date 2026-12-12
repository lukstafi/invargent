import JCA.Counter.Machine

namespace JCA.Stacks

/-- Digits start at one. Zero is the empty stack, even when every
    symbol of a nonempty stack is the first letter in the alphabet. -/
structure Codec (A : Type) where
  base : Nat
  positive : 0 < base
  digit : A → Nat
  nonzero : ∀ a, 0 < digit a
  small : ∀ a, digit a < base
  unique : ∀ {a b}, digit a = digit b → a = b

namespace Codec
variable {A : Type}

def ofCover [DecidableEq A] (xs : Binary.Cover A) : Codec A where
  base := xs.items.length+1
  positive := Nat.succ_pos _
  digit x := xs.number x + 1
  nonzero _ := Nat.succ_pos _
  small x := Nat.succ_lt_succ (xs.number_lt x)
  unique e := xs.number_inj (Nat.succ.inj e)

def indexed (k : Nat) : Codec (Fin k) where
  base := k+1
  positive := Nat.succ_pos _
  digit x := x.val + 1
  nonzero _ := Nat.succ_pos _
  small x := Nat.succ_lt_succ x.isLt
  unique e := Fin.ext (Nat.succ.inj e)

variable (c : Codec A)

def pack : List A → Nat
  | [] => 0
  | a::xs => c.base * pack xs + c.digit a

theorem pack_zero (xs : List A) : c.pack xs = 0 ↔ xs = [] := by
  cases xs with
  | nil => simp [pack]
  | cons x t =>
    have := c.nonzero x
    simp [pack]
    omega

theorem top {xs : List A} {a : A} {n : Nat}
    (h : c.pack xs = c.base*n + c.digit a) :
    ∃ t, xs = a::t ∧ c.pack t = n := by
  cases xs with
  | nil =>
    have := c.nonzero a
    rw [pack] at h
    omega
  | cons b t =>
    rw [pack] at h
    have e := congrArg (· % c.base) h
    simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt (c.small a),Nat.mod_eq_of_lt (c.small b)] at e
    obtain rfl := c.unique e
    exact ⟨t,rfl,Nat.eq_of_mul_eq_mul_left c.positive (Nat.add_right_cancel h)⟩

theorem injective {xs ys : List A} (h : c.pack xs = c.pack ys) : xs = ys := by
  induction ys generalizing xs with
  | nil => exact (c.pack_zero xs).mp h
  | cons a ys ih =>
    obtain ⟨t,rfl,eq⟩ := c.top (xs := xs) (a := a) (n := c.pack ys) h
    rw [ih eq]

theorem bound (xs : List A) : c.pack xs < c.base^xs.length := by
  induction xs with
  | nil => simp [pack]
  | cons a xs ih =>
    have le := Nat.mul_le_mul_left c.base ih
    rw [Nat.mul_succ] at le
    rw [List.length_cons,Nat.pow_succ',pack]
    have := c.small a
    omega

end Codec
end JCA.Stacks
