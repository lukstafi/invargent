import JCA.PurePin.Count

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

namespace Blocks
variable (R : Instance)

def stride := R.capacity + R.capacity + 1
def margin := (R.groups + 1) * stride R
def start (j : R.Group) := margin R + j.val * stride R
def atPort (i : R.Input) := start R i.row + i.pos.val

theorem start_lo (j : R.Group) : margin R ≤ start R j := Nat.le_add_right ..

theorem wide : R.capacity < margin R := by
  rw [margin,Nat.succ_mul,stride]
  omega

theorem window (i : R.Input) :
    margin R ≤ atPort R i ∧ atPort R i < margin R + margin R := by
  have m := Nat.mul_le_mul_right (stride R) i.row.isLt
  rw [Nat.succ_mul] at m
  have := i.pos.isLt
  unfold atPort start margin
  rw [Nat.succ_mul]
  unfold stride at *
  omega

theorem gap {a b : R.Input} (h : a.row < b.row) :
    atPort R a + R.capacity < atPort R b := by
  have le := Nat.mul_le_mul_right (stride R) (show a.row.val+1 ≤ b.row.val from h)
  rw [Nat.succ_mul] at le
  have := a.pos.isLt
  unfold atPort start
  unfold stride at *
  omega

theorem same_row {a b : R.Input}
    (h : atPort R a ≤ atPort R b + R.capacity)
    (g : atPort R b ≤ atPort R a + R.capacity) : a.row = b.row := by
  apply Fin.ext
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge h (gap R (a := b) (b := a) lt))
  · exact Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge g (gap R (a := a) (b := b) lt))

theorem injective {a b : R.Input} (eq : atPort R a = atPort R b) : a = b := by
  have same := same_row R (a := a) (b := b) (by omega) (by omega)
  obtain ⟨i,p⟩ := a
  obtain ⟨j,q⟩ := b
  change i = j at same
  subst j
  change start R i + p.val = start R i + q.val at eq
  have e : p = q := Fin.ext (by omega)
  rw [e]

theorem positive (s : R.Input) : 0 < atPort R s :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le (wide R) (window R s).1)

end Blocks

end JCA.PurePin
