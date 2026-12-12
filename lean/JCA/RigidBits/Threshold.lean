import JCA.RigidBits.FixedLanguage
import JCA.FixedAlias.Small

namespace JCA.RigidBits.Tiny
open Chains DAG Turing Turing.Diagonal
open TinyRigid (Xv Yv)

def Frame.firstSize (f : Frame) := (row.pack (f.left,Yv,.fork Xv Xv)).length

theorem first_size (f : Frame) :
    f.firstSize = 11 + f.left.length + written f.left := by
  rw [Frame.firstSize,row_size]
  change 1 + f.left.length + written f.left + 1 + 3 + 6 = _
  omega

theorem small (f : Frame) (h : f.firstSize < 18) : FixedAlias.Small f.left := by
  intro e m
  rw [first_size] at h
  have pos : f.left.length ≠ 0 := by
    intro z
    rw [List.length_eq_zero_iff.mp z] at m
    contradiction
  have k : nodes e.1 + nodes e.2 ≤ written f.left :=
    JCA.in_sum (List.mem_map.mpr ⟨e,m,rfl⟩)
  rw [nodes_eq,nodes_eq] at k
  omega

def Short (s : Bits) := ∃ f, decode s = some f ∧ f.firstSize < 18

def shortSolve (s : Bits) :=
  match decode s with
  | none => false
  | some f => decide (f.firstSize < 18) && FixedAlias.solve f.rules f.header f.input

/-- With fewer than eighteen bits in the first row, solve the entire
    problem regardless of the second row's size. -/
theorem shortSolve_iff (s : Bits) : shortSolve s = true ↔ Short s ∧ Yes s := by
  cases h : decode s with
  | none => simp [shortSolve,Short,Yes,h]
  | some f =>
    by_cases e : f.firstSize < 18
    · have ok : FixedAlias.solve f.rules f.header f.input = true ↔ f.Query :=
        FixedAlias.solve_iff _ _ _ (small f e)
      simp [shortSolve,Short,Yes,h,e,ok]
    · simp [shortSolve,Short,h,e]

theorem short_correct (s : Bits) (h : Short s) : shortSolve s = true ↔ Yes s :=
  (shortSolve_iff s).trans (and_iff_right h)

/-- At eighteen bits, a single fixed first row already suffices for
    every Turing-recognizable binary language. -/
theorem at_threshold (L : Bits → Prop) (h : ∃ p : Program, p.Language L) :
    ∃ c : Code, ∀ w, ∃ f, decode (c.apply w) = some f ∧
      f.firstSize = 18 ∧ f.left = [FixedAlias.aliasRule] ∧ (f.Query ↔ L w) := by
  obtain ⟨p,h⟩ := h
  refine ⟨Fixed.compile p,fun w => ?_⟩
  rw [Fixed.output]
  refine ⟨_,Fixed.valid _ _ _ _,rfl,rfl,?_⟩
  rw [← encode_iff,← Fixed.encoded,Fixed.target_tiny]
  exact h w

end JCA.RigidBits.Tiny
