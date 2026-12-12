import JCA.RigidBits.Verify

namespace JCA.RigidBits
open Chains
variable {A : Type}

def height : Data Unit → Nat
  | .leaf _ => 0
  | .fork l r => max (height l) (height r) + 1

/-- Try the constant, then every pair of smaller trees. Only the
    current candidate and the stack of continuations need be built. -/
def visit : Nat → (Data Unit → Option A) → Option A
  | 0, f => f (.leaf ())
  | k+1, f =>
    match f (.leaf ()) with
    | some a => some a
    | none => visit k fun l => visit k fun r => f (.fork l r)

theorem found {k : Nat} {f : Data Unit → Option A} {a : A}
    (hit : visit k f = some a) : ∃ t, height t ≤ k ∧ f t = some a := by
  induction k generalizing f with
  | zero => exact ⟨.leaf (),Nat.le_refl _,hit⟩
  | succ k ih =>
    rw [visit] at hit
    split at hit
    · rename_i t h
      exact ⟨.leaf (),Nat.zero_le _,h.trans hit⟩
    · obtain ⟨l,hl,h⟩ := ih hit
      obtain ⟨r,hr,m⟩ := ih h
      exact ⟨.fork l r,Nat.succ_le_succ (Nat.max_le.mpr ⟨hl,hr⟩),m⟩

theorem visits {k : Nat} {f : Data Unit → Option A} {t : Data Unit}
    (room : height t ≤ k) (ok : (f t).isSome = true) : (visit k f).isSome = true := by
  induction k generalizing f t with
  | zero =>
    cases t with
    | leaf => exact ok
    | fork => contradiction
  | succ k ih =>
    rw [visit]
    split
    · rfl
    · rename_i no
      cases t with
      | leaf u => cases u; rw [no] at ok; contradiction
      | fork l r =>
        have small := Nat.max_le.mp (Nat.le_of_succ_le_succ room)
        exact ih small.1 (ih small.2 ok)

def attempt (I : RigidCode.Instance) (k : Nat) : Option Witness :=
  visit k fun l => visit k fun r =>
    if validate I (l,r) then some (l,r) else none

theorem attempt_sound {I : RigidCode.Instance} {k : Nat} {w : Witness}
    (h : attempt I k = some w) : height w.1 ≤ k ∧ height w.2 ≤ k ∧ I.Solves (subst w) := by
  obtain ⟨l,hl,hit⟩ := found h
  obtain ⟨r,hr,eq⟩ := found hit
  split at eq
  · rename_i checked
    cases eq
    exact ⟨hl,hr,(validates ..).mp checked⟩
  · contradiction

theorem attempt_complete {I : RigidCode.Instance} {k : Nat} {w : Witness}
    (l : height w.1 ≤ k) (r : height w.2 ≤ k) (ok : I.Solves (subst w)) :
    (attempt I k).isSome = true := by
  unfold attempt
  apply visits l
  apply visits r
  rw [if_pos ((validates ..).mpr ok)]
  rfl

end JCA.RigidBits
