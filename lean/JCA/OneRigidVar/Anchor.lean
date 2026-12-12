import JCA.OneRigidVar.Recognizer

/- Choose a state absent from the left children of all representatives.
   This works even for a one-letter alphabet and a one-state machine. -/
namespace JCA.OneRigidVar
open Chains TreeTest

variable {C S : Type}

def depth : Data C → Nat
  | .leaf _ => 0
  | .fork l _ => depth l + 1

def longest (seed : Data C) : List (Data C) → Data C
  | [] => seed
  | x :: xs =>
    let y := longest seed xs
    if depth y < depth x then x else y

theorem longest_mem (seed : Data C) (xs : List (Data C)) :
    longest seed xs = seed ∨ longest seed xs ∈ xs := by
  induction xs with
  | nil => exact .inl rfl
  | cons x xs ih =>
    rw [longest]
    split
    · exact .inr (.head _)
    · exact ih.imp_right (.tail _)

theorem longest_max (seed : Data C) {xs : List (Data C)} {t : Data C} (h : t ∈ xs) :
    depth t ≤ depth (longest seed xs) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [longest]
    rcases List.mem_cons.mp h with rfl|m
    · split <;> omega
    · have := ih m
      split <;> omega

namespace Anchor
variable (M : Machine C S) [DecidableEq S]

def canonical (t : Data C) := (M.representative (M.eval t)).getD t

theorem canonical_mem (t : Data C) : canonical M t ∈ M.witnesses := by
  obtain ⟨u,h⟩ := M.represented t
  rw [canonical,h]
  exact M.representative_mem_witnesses h

theorem canonical_eval (t : Data C) : M.eval (canonical M t) = M.eval t := by
  obtain ⟨u,h⟩ := M.represented t
  rw [canonical,h]
  exact M.eval_representative h

theorem unique {x y : Data C} (m : x ∈ M.witnesses) (n : y ∈ M.witnesses)
    (eq : M.eval x = M.eval y) : x = y := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp n
  rw [M.valid_table _ ha,M.valid_table _ hb] at eq
  rw [M.table_eq] at ha hb
  exact congrArg Prod.snd (M.unique ha hb eq)

variable (base : C)

def pivot := longest (canonical M (.leaf base)) M.witnesses

theorem pivot_mem : pivot M base ∈ M.witnesses := by
  rcases longest_mem (canonical M (.leaf base)) M.witnesses with eq|m
  · rw [pivot,eq]
    exact canonical_mem ..
  · exact m

/-- A parent with the pivot state on its left would be strictly deeper
    than the pivot. Uniqueness identifies the actual left subtree. -/
theorem absent {l r : Data C} (h : Data.fork l r ∈ M.witnesses) :
    M.eval l ≠ M.eval (pivot M base) := by
  intro eq
  have e := unique M (M.closed_witnesses _ _ h).1 (pivot_mem M base) eq
  have le : depth l + 1 ≤ depth (pivot M base) := longest_max _ h
  rw [e] at le
  exact Nat.not_succ_le_self _ le

def other := Data.fork (pivot M base) (pivot M base)

def normal := canonical M (other M base)

theorem normal_mem : normal M base ∈ M.witnesses := canonical_mem ..

theorem normal_eval : M.eval (normal M base) = M.eval (other M base) := canonical_eval ..

end Anchor
end JCA.OneRigidVar
