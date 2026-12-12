import JCA.OffsetRun.CurveCancel
import JCA.Offsets.Sidon

namespace JCA.OffsetRun.Curve
open Primes

/-- An ordinary integer encoding of a point on y = ix² modulo p.
    Doubling the radix prevents carries in comparisons of two sums. -/
def mark (p i a : Nat) := a*(2*p) + (i*(a*a)) % p + 1

variable {p i x a b u v c w : Nat}

theorem split (hp : 0 < p)
    (eq : mark p i a + mark p x v = mark p i b + mark p x u) :
    a+v = b+u ∧ (i*(a*a)+x*(v*v)) % p = (i*(b*b)+x*(u*u)) % p := by
  have low (y z : Nat) : y%p + z%p < 2*p := by
    have := Nat.mod_lt y hp
    have := Nat.mod_lt z hp
    omega
  have h : (a+v)*(2*p) + (i*(a*a) % p + x*(v*v) % p) =
      (b+u)*(2*p) + (i*(b*b) % p + x*(u*u) % p) := by
    unfold mark at eq
    rw [Nat.add_mul,Nat.add_mul]
    omega
  obtain ⟨e,d⟩ := Offsets.split h (low _ _) (low _ _)
  exact ⟨e,by rw [Nat.add_mod,Nat.add_mod (i*(b*b)) (x*(u*u))]; exact congrArg (· % p) d⟩

theorem injective (hp : 0 < p) (eq : mark p i a = mark p i b) : a = b := by
  have e := (split hp (congrArg (· + mark p i a) eq)).1
  omega

private theorem square {d : Nat} (h : b = a+d) : i*(b*b) = i*(a*a)+d*(i*(a+b)) := by
  have e : b*b = a*a+d*(a+b) := by
    simp only [h,Nat.mul_add,Nat.add_mul,Nat.mul_comm d a]
    omega
  rw [e,Nat.mul_add,Nat.mul_left_comm i d]

private theorem oriented (hp : Prime p) (lt : a < b) (hb : b < p)
    (eq : mark p i a + mark p x v = mark p i b + mark p x u) :
    (i*(a+b)) % p = (x*(u+v)) % p := by
  obtain ⟨e,h⟩ := split (by have := hp.1; omega) eq
  obtain ⟨d,step⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have step' : v = u + d := by omega
  rw [square (i := x) step',square (i := i) step, ← Nat.add_assoc,
    Nat.add_right_comm (i*(a*a)) (d*(i*(a+b)))] at h
  exact scale_mod hp (by omega : 0 < d) (by omega) h.symm

theorem slope (hp : Prime p) (ha : a < p) (hb : b < p) (ne : a ≠ b)
    (eq : mark p i a + mark p x v = mark p i b + mark p x u) :
    (i*(a+b)) % p = (x*(u+v)) % p := by
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · exact oriented hp lt hb eq
  · rw [Nat.add_comm a b,Nat.add_comm u v]
    exact oriented hp gt ha eq.symm

private theorem coeff (hp : Prime p) (lt : b < c) (hc : c < p) (hi : i < p) (hx : x < p)
    (shift : b+w = c+v)
    (s : (i*(a+b)) % p = (x*(u+v)) % p)
    (t : (i*(a+c)) % p = (x*(u+w)) % p) : i = x := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have f : w = v+d := by omega
  rw [e,f,← Nat.add_assoc,← Nat.add_assoc u,Nat.mul_add i (a+b),Nat.mul_add x (u+v),
    Nat.mul_comm i d,Nat.mul_comm x d] at t
  apply scale_unique hp (by omega : 0 < d) (by omega) hi hx (z := i*(a+b))
  rw [t]
  exact sum_mod s.symm rfl

/-- Three distinct common points of two integer translates recover both
    the coefficient and the position of the first point. -/
theorem three (hp : Prime p) (odd : 2 < p)
    (pos : 0 < i) (hi : i < p) (hx : x < p)
    (ha : a < p) (hb : b < p) (hc : c < p) (hu : u < p)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (first : mark p i a + mark p x v = mark p i b + mark p x u)
    (second : mark p i a + mark p x w = mark p i c + mark p x u) :
    i = x ∧ a = u := by
  have e := (split (by omega) first).1
  have f := (split (by omega) second).1
  have s := slope hp ha hb ab first
  have t := slope hp ha hc ac second
  have same : i = x := by
    rcases Nat.lt_or_gt_of_ne bc with lt|gt
    · exact coeff hp lt hc hi hx (by omega) s t
    · exact coeff hp gt hb hi hx (by omega) t s
  subst x
  have h := sum_mod (factor_mod hp pos hi s) (congrArg (· % p) e)
  rw [show a+b+(a+v) = (b+v)+2*a by omega,show u+v+(b+u) = (b+v)+2*u by omega] at h
  exact ⟨rfl,scale_unique hp (by decide : 0 < 2) odd ha hu h⟩

end JCA.OffsetRun.Curve
