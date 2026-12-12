import JCA.GroupRun.Mass

namespace JCA.GroupRun
open Groups
open Words (Signature Letter)
variable {S : Type} {rank : S → Nat} {m k : Nat} (s : Signature rank) (b : Letter rank)

theorem meet_mass (n : Nat) : mass (meet rank n) ≤ n*(stride n*3) :=
  port_bound _ _ (fun _ _ => Nat.le_refl _)

theorem pins_mass (n : Nat) : mass (pins s n) ≤ n*(stride n*3) := by
  apply port_bound
  simp [fee,Colouring.size,Words.base_size]

theorem agree_mass (n : Nat) : mass (agree rank n) ≤ n*(stride n*3) :=
  port_bound _ _ (fun _ _ => Nat.le_refl _)

theorem grouped_mass (n : Nat) : mass (grouped s n) ≤ n*(stride n*(n+3)) := by
  apply port_bound
  intro i j
  simp [fee,Colouring.size,signal,Tandem.Growth.nodes,Words.base_size]
  omega

theorem tag_mass (n : Nat) : mass (tags s b n) ≤ n*(stride n*(stride n+n+5)) := by
  apply Nat.le_trans (flat_bound _ _ (stride n*(stride n+n+5)) ?_)
  · rw [LowerRun.indices_length]; exact Nat.le_refl _
  · intro i
    apply Nat.le_trans (map_bound _ _ (stride n+n+5) ?_)
    · rw [LowerRun.indices_length]
      exact Nat.mul_le_mul_right _ (Nat.le_of_succ_le (width_bound i))
    · intro j
      have := width_bound i
      simp [fee,Colouring.size,label,Tandem.Growth.nodes,Words.base_size]
      omega

variable (gs : Tandem.Tests rank m k)

theorem low_mass : mass (low s gs) ≤ k*4 := by
  apply Nat.le_trans (map_bound _ _ 4 ?_)
  · rw [LowerRun.indices_length]; exact Nat.le_refl _
  · intro j
    cases gs j <;> simp [fee,lowGate,data,Colouring.size,Words.base_size,Words.step_size]

theorem sample_mass : mass (sample s gs) ≤ m*4 + k*6 := by
  rw [sample,mass_append]
  apply Nat.add_le_add
  · apply Nat.le_trans (map_bound _ _ 4 ?_)
    · rw [LowerRun.indices_length]; exact Nat.le_refl _
    · simp [fee,Colouring.size,Words.tip_size]
  · apply Nat.le_trans (flat_bound _ _ 6 ?_)
    · rw [LowerRun.indices_length]; exact Nat.le_refl _
    · intro j
      cases gs j <;> simp [link,mass,Colouring.written,Colouring.size]

end JCA.GroupRun
