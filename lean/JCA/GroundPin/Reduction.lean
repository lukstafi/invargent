import JCA.GroundPin.Written

namespace JCA.GroundPin
open Pattern Partition LinearExamples
variable {S H : Type} {rank : S → Nat}

open Polynomial
variable (A : Alphabet rank) (R : Instance)

def cost := ((names R.items).map R.weight).sum + R.items

theorem quadratic : size A R ≤ (18 + 6*rank A.g) * (cost R + 1)^2 := by
  let gr : Growth (allowance (rank A.g)) := by
    change Growth (fun s => allowance (rank A.g) s)
    unfold allowance
    repeat' first | exact linear | exact constant _ | apply plus | apply times
  have h : allowance (rank A.g) 1 = 18 + 6 * rank A.g := by
    simp [allowance]
    omega
  rw [← h,cost,R.total]
  exact Nat.le_trans (estimate A R) (gr.le _)

theorem complete (x : Port R) : (sample A R x).vars = [] :=
  List.eq_nil_iff_forall_not_mem.mpr (fun y h => no_lift _ _ ((mem_vars _ y).mp h))

theorem independent : Independent (ports R) [sample A R] := by
  intro e mem
  obtain rfl := List.mem_singleton.mp mem
  simp only [Restricted.Linear,complete]
  induction ports R <;> simp_all

/-- Hardness on every infinite free tree signature. The only external
    ingredient in the complexity corollary is strong 3-Partition hardness. -/
theorem every_signature (v : Tree rank) (g : S) (pos : 0 < rank g) :
    ∃ A : Alphabet rank, A.g = g ∧ ∀ R : Instance, R.Three →
      (Plain (D A R) (C A R) [sample A R] ↔ R.Triples) ∧
      Independent (ports R) [sample A R] ∧
      (∀ x, (sample A R x).vars = []) ∧
      size A R ≤ (18 + 6*rank g) * (cost R+1)^2 := by
  obtain ⟨a⟩ := Certificate.has_zero v
  let A : Alphabet rank := ⟨a.letter,a.nullary,g,⟨0,pos⟩⟩
  exact ⟨A,rfl,fun R h =>
    ⟨reduction h A,independent A R,complete A R,quadratic A R⟩⟩

end JCA.GroundPin
