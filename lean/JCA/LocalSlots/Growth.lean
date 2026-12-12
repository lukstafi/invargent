import JCA.LocalSlots.Counting

namespace JCA.LocalSlots.Size
open Programs Pattern Branching

variable {S X H B : Type} {r : S → Nat} {d p v : Nat}

def trees (p letters vars d : Nat) := (letters+vars+1)^((p+1)^d)

theorem positive (p l v d : Nat) : 0 < trees p l v d := Nat.pow_pos (Nat.succ_pos _)

theorem expand (p l v d : Nat) :
    v + l * (trees p l v d)^p ≤ trees p l v (d+1) := by
  let b := trees p l v d
  have pos := positive p l v d
  have grow : l + v ≤ b := by
    apply Nat.le_trans (Nat.le_succ _)
    have e : 1 ≤ (p+1)^d := Nat.pow_pos (Nat.succ_pos _)
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos (l+v)) e
  have one : 1 ≤ b^p := Nat.pow_pos pos
  have step : trees p l v (d+1) = b * b^p := by
    unfold b trees
    rw [Nat.pow_succ (p+1),Nat.pow_mul,Nat.pow_succ,Nat.mul_comm]
  rw [step]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ grow)
  rw [Nat.add_mul,Nat.add_comm]
  exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left v one) _

theorem terms (xs : List S) (vs : List H) (rank : ∀ s, r s ≤ p) :
    (Decision.terms r xs vs d).length ≤ trees p xs.length vs.length d := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [Decision.terms,List.length_append,List.length_map]
    apply Nat.le_trans _ (expand ..)
    apply Nat.add_le_add_left
    apply flat_le
    intro s
    rw [List.length_map,tuples]
    exact Nat.le_trans (Nat.pow_le_pow_left ih _)
      (Nat.pow_le_pow_right (positive ..) (rank s))

theorem holes (rank : ∀ s, r s ≤ p) (q : Pattern r H)
    (h : Decision.height q ≤ d) : q.vars.length ≤ (p+1)^d := by
  rw [← Decision.height_iff] at h
  induction d generalizing q with
  | zero => cases h
  | succ d ih =>
    cases q with
    | hole => exact Nat.pow_pos (Nat.succ_pos _)
    | node s f =>
      let js := List.ofFn (id : Fin (r s) → _)
      have cap := flat_le js (fun i => (f i).vars) ((p+1)^d) (fun i => ih _ (h i))
      rw [List.flatMap_def,Binary.map_ofFn] at cap
      rw [vars,Nat.pow_succ,Nat.mul_comm]
      exact Nat.le_trans cap (Nat.mul_le_mul_right _ (by
        rw [show js.length = r s from List.length_ofFn]
        exact Nat.le_succ_of_le (rank s)))

theorem placeholder (syms : Roster S) (rank : ∀ s, r s ≤ p) :
    width r syms d ≤ (p+1)^d := by
  apply max_le
  intro _ m
  obtain ⟨q,e,rfl⟩ := List.mem_map.mp m
  exact holes rank q ((Decision.height_iff q).mp ((Decision.mem_terms syms.complete _).mp e).1)

end JCA.LocalSlots.Size
