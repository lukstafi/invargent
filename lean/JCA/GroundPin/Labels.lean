import JCA.GroundPin.Read

namespace JCA.GroundPin
open Pattern Partition LinearExamples
variable {S H : Type} {rank : S → Nat}

variable (R : Instance)

def block (j : R.Group) := j.val * (R.capacity + R.capacity)
def mark (s : R.Step) := block R s.row + s.pos.val + 1
def limit := R.groups * (R.capacity + R.capacity)
def target (s : R.Step) := limit R - (block R s.row + s.pos.val)
def signal (t : R.Token) := limit R + t.pos.val + 1

theorem below (s : R.Step) : mark R s ≤ limit R := by
  have le := Nat.mul_le_mul_right (R.capacity + R.capacity) s.row.isLt
  rw [Nat.succ_mul] at le
  have : s.pos.val < R.capacity := s.pos.isLt
  unfold mark block limit
  omega

theorem gap {a b : R.Step} (h : a.row < b.row) :
    mark R a + R.capacity < mark R b := by
  have le := Nat.mul_le_mul_right (R.capacity + R.capacity)
    (show a.row.val + 1 ≤ b.row.val from h)
  rw [Nat.succ_mul] at le
  have : a.pos.val < R.capacity := a.pos.isLt
  unfold mark block
  omega

theorem same_group {a b : R.Step} (h : mark R a ≤ mark R b + R.capacity)
    (g : mark R b ≤ mark R a + R.capacity) : a.row = b.row := by
  apply Fin.ext
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge h (gap R (a := b) (b := a) lt))
  · exact Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge g (gap R (a := a) (b := b) lt))

theorem injective {a b : R.Step} (eq : mark R a = mark R b) : a = b := by
  have same := same_group R (a := a) (b := b) (by omega) (by omega)
  obtain ⟨j,p⟩ := a
  obtain ⟨k,q⟩ := b
  change j = k at same
  subst k
  change block R j + p.val + 1 = block R j + q.val + 1 at eq
  have e : p = q := Fin.ext (by omega)
  rw [e]

theorem pack {u v : R.Token} {a b : R.Step} (promise : R.Three)
    {d : Nat}
    (x : d + mark R a = signal R u) (y : d + mark R b = signal R v) : a.row = b.row := by
  have p := (promise.range u.row).2
  have q := (promise.range v.row).2
  have i := u.pos.isLt
  have j := v.pos.isLt
  unfold signal at x y
  apply same_group R <;> omega

end JCA.GroundPin
