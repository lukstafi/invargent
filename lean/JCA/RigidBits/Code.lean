import JCA.RigidBits.Layout

namespace JCA.RigidBits.Tiny
open DAG

/-- Four fixed bit strings. Each input bit selects one of two
    prefix-free blocks, emitted in reverse input order. -/
structure Code where
  front : Bits
  block : Bool → Bits
  back : Bits
  unique : ∀ {a b : Bool} {s t : Bits}, block a ++ s = block b ++ t → a = b ∧ s = t

namespace Code
variable (c : Code)

def apply (w : Bits) := c.front ++ w.reverse.flatMap c.block ++ c.back

theorem nonempty (b : Bool) : c.block b ≠ [] := by
  intro h
  have eq : c.block (!b) ++ [] = c.block b ++ c.block (!b) := by simp [h]
  exact (Bool.not_eq_self b).mp (c.unique eq).1

private theorem budget (w : Bits) : w.length ≤ (w.flatMap c.block).length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons b w ih =>
    have h : (c.block b).length ≠ 0 := by simpa using c.nonempty b
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem expands (w : Bits) : w.length ≤ (c.apply w).length := by
  have h := c.budget w.reverse
  rw [List.length_reverse] at h
  rw [apply,List.length_append,List.length_append]
  omega

theorem size (w : Bits) :
    (c.apply w).length = c.front.length + c.back.length +
      (c.block false).length * w.count false + (c.block true).length * w.count true := by
  rw [apply,List.length_append,List.length_append]
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.reverse_cons,List.flatMap_append,List.length_append]
    simp only [List.length_flatMap] at ih ⊢
    cases b <;> simp [List.count_cons,Nat.mul_succ] at ih ⊢ <;> omega

private theorem starts (b : Bool) (t : Bits) :
    ((c.block b ++ t).take (c.block false).length = c.block false) ↔ b = false := by
  constructor
  · intro e
    have eq := List.take_append_drop (c.block false).length (c.block b ++ t)
    rw [e] at eq
    exact (c.unique eq.symm).1
  · rintro rfl
    exact List.take_left

/-- Decode the blocks greedily. The final comparison in `decode`
    checks both fixed strings and the validity of every block. -/
private def scan : Nat → Bits → Bits
  | 0, _ => []
  | k+1, s =>
    if s = [] then []
    else if s.take (c.block false).length = c.block false then
      false :: scan k (s.drop (c.block false).length)
    else true :: scan k (s.drop (c.block true).length)

private theorem scan_exact (w : Bits) {k : Nat} (h : w.length ≤ k) :
    c.scan k (w.flatMap c.block) = w := by
  induction w generalizing k with
  | nil => cases k <;> simp [scan]
  | cons b w ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      have pos : c.block b ++ w.flatMap c.block ≠ [] := by simp [c.nonempty]
      have rest := ih (Nat.le_of_succ_le_succ h)
      rw [List.flatMap_cons,scan,if_neg pos]
      simp only [c.starts]
      cases b <;> simp [rest]

def candidate (s : Bits) : Bits :=
  let body := (s.drop c.front.length).take (s.length - c.front.length - c.back.length)
  (c.scan body.length body).reverse

theorem inverse (w : Bits) : c.candidate (c.apply w) = w := by
  have len : (c.apply w).length - c.front.length - c.back.length =
      (w.reverse.flatMap c.block).length := by
    rw [apply,List.length_append,List.length_append]; omega
  unfold candidate
  rw [len,apply,List.append_assoc,List.drop_left,List.take_left]
  exact (congrArg List.reverse (c.scan_exact w.reverse (c.budget _))).trans (List.reverse_reverse _)

def decode (s : Bits) : Option Bits :=
  let w := c.candidate s
  if c.apply w = s then some w else none

theorem decode_iff (s w : Bits) : c.decode s = some w ↔ s = c.apply w := by
  constructor
  · intro h
    unfold decode at h
    dsimp only at h
    split at h
    · rename_i e
      exact e.symm.trans (congrArg c.apply (Option.some.inj h))
    · contradiction
  · rintro rfl
    simp [decode,inverse]

theorem injective {v w : Bits} (e : c.apply v = c.apply w) : v = w :=
  (c.inverse v).symm.trans ((congrArg c.candidate e).trans (c.inverse w))

end Code

end JCA.RigidBits.Tiny
