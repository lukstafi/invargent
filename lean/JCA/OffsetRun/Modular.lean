import JCA.OffsetRun.Cancellation
import JCA.Offsets.Cover

namespace JCA.OffsetRun.Short
open Offsets
variable {n p : Nat}

def stride (n : Nat) := 4*n+1

def code (i : Fin n) (j : Port n) := j.val * (i.val*stride n+j.val)

/-- The high digit gives the port. The low digit is a quadratic
    residue with a group-dependent linear term. -/
def label (p : Nat) (i : Fin n) (j : Port n) :=
  j.val * (2*(p*p)) + code i j % (p*p) + 1

def coord (i : Fin n) (a b : Port n) := i.val*stride n + (a.val + b.val)

theorem small_sum (a b : Port n) : a.val + b.val < stride n := by
  have x : a.val < 2*n+1 := a.isLt
  have y : b.val < 2*n+1 := b.isLt
  unfold stride
  omega

theorem small_coord (big : count n < p) (i : Fin n) (a b : Port n) : coord i a b < p*p := by
  have small := small_sum a b
  have h := Nat.mul_le_mul_right (stride n) i.isLt
  rw [Nat.succ_mul] at h
  have e : n*stride n ≤ count n * count n := by
    simp only [stride,count,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,
      Nat.mul_left_comm n 2,Nat.mul_left_comm n 4]
    omega
  have := Nat.mul_le_mul (Nat.le_of_lt big) (Nat.le_of_lt big)
  unfold coord
  omega

theorem parts (hp : 0 < p) {i x : Fin n} {a b u v : Port n}
    (eq : label p i a + label p x v = label p i b + label p x u) :
    a.val+v.val = b.val+u.val ∧ (code i a + code x v) % (p*p) = (code i b + code x u) % (p*p) := by
  let q := p*p
  have low (y z : Nat) : y%q + z%q < 2*q := by
    have h : 0 < q := Nat.mul_pos hp hp
    have := Nat.mod_lt y h
    have := Nat.mod_lt z h
    omega
  have h : (a.val+v.val)*(2*q) + (code i a % q + code x v % q) =
      (b.val+u.val)*(2*q) + (code i b % q + code x u % q) := by
    unfold label at eq
    rw [Nat.add_mul,Nat.add_mul]
    unfold q
    omega
  obtain ⟨e,d⟩ := Offsets.split h (low _ _) (low _ _)
  exact ⟨e,by rw [Nat.add_mod,Nat.add_mod (code i b) (code x u)]; exact congrArg (· % q) d⟩

theorem shift {i : Fin n} {a b : Port n} {d : Nat} (h : b.val = a.val+d) :
    code i b = code i a + d*coord i a b := by
  simp only [code,coord,h,Nat.add_mul,Nat.mul_add,Nat.mul_comm d a.val]
  omega

theorem ordered (hp : Primes.Prime p) (big : count n < p) {i x : Fin n} {a b u v : Port n}
    (lt : a.val < b.val) (eq : label p i a + label p x v = label p i b + label p x u) :
    i = x ∧ a = u ∧ b = v := by
  obtain ⟨e,h⟩ := parts (by have := hp.1; omega) eq
  obtain ⟨d,step⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have step' : v.val = u.val + d := by omega
  rw [shift (i := x) (a := u) step',shift (i := i) (a := a) step,
    ← Nat.add_assoc, Nat.add_right_comm (code i a) (d*coord i a b)] at h
  have dc : d < p := by have := b.isLt; omega
  have match' := Primes.residue hp (by omega : 0 < d) dc _
    (small_coord big x u v) (small_coord big i a b) h
  obtain ⟨group,pair⟩ := Offsets.split match' (small_sum u v) (small_sum a b)
  exact ⟨Fin.ext group.symm, Fin.ext (by omega),Fin.ext (by omega)⟩

theorem fresh (hp : Primes.Prime p) (big : count n < p) : Offsets.Fresh (label (n := n) p) := by
  refine ⟨fun _ _ => Nat.succ_pos _,?_,?_⟩
  · intro i a b eq
    have h := parts (by have := hp.1; omega)
      (congrArg (· + label p i a) eq)
    exact Fin.ext (by omega)
  · intro i x a b u v ne eq
    rcases Nat.lt_trichotomy a.val b.val with lt|e|gt
    · exact ordered hp big lt eq
    · exact (ne (Fin.ext e)).elim
    · obtain ⟨rfl,rfl,rfl⟩ := ordered hp big gt eq.symm
      exact ⟨rfl,rfl,rfl⟩

end JCA.OffsetRun.Short
