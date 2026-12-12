import JCA.RigidBits.Layout
import JCA.RigidBits.Input

namespace JCA.RigidBits.Tiny
open Chains Turing
open TinyRigid (Bin)

theorem literal_nodes (t : Bin) : nodes (X := _ ⊕ Bool) (TreeTest.literal t) = t.nodes := by
  induction t <;> simp_all [TreeTest.literal,nodes,Data.nodes]

theorem literal_size (t : Bin) : 2 * (literal t).length = 3 * t.nodes + 1 := by
  rw [literal,term_size,literal_nodes]
  have h := twice_extra (TreeTest.literal t)
  rw [literal_nodes,literal_occurrences] at h
  omega

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

/-- The bit cost of a letter includes the binary node that links
    the letter to the remainder of the input. -/
def bitCost (a : A) := (block M qs as a).length

theorem twice_bitCost (a : A) :
    2 * bitCost M qs as a = 3 * TinyRigid.cost M qs as a := by
  rw [bitCost,block,List.length_cons]
  have h := literal_size (TinyRigid.letter M qs as a)
  have p := TinyRigid.push_nodes M qs as a (.leaf ())
  rw [TinyRigid.push] at p
  change (TinyRigid.letter M qs as a).nodes + 1 + 1 = 1 + TinyRigid.cost M qs as a at p
  omega

theorem cost_saving (a : A) :
    bitCost M qs as a + 9 = RigidBits.bitCost M qs as a := by
  have := twice_bitCost M qs as a
  have := RigidBits.twice_bitCost M qs as a
  have := TinyRigid.cost_saving M qs as a
  omega

theorem input_exact (w : List A) :
    (target M qs as w).length =
      (target M qs as []).length + (w.map (bitCost M qs as)).sum := by
  rw [factorization,factorization]
  have e : (w.reverse.flatMap (block M qs as)).length =
      (w.map (bitCost M qs as)).sum := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [List.reverse_cons,List.flatMap_append,List.length_append,ih]
      simp [bitCost,Nat.add_comm]
  simp only [List.length_append,e,List.reverse_nil,List.flatMap_nil,List.length_nil]
  omega

/-- Relative to their respective blank inputs, the reduced equations
    save exactly nine bits per input letter. -/
theorem input_saving (w : List A) :
    (target M qs as w).length + 9 * w.length + (pack (RigidCode.question M qs as [])).length =
    (pack (RigidCode.question M qs as w)).length + (target M qs as []).length := by
  rw [input_exact M qs as w,RigidBits.input_exact M qs as w]
  induction w with
  | nil => simp [Nat.add_comm]
  | cons a w ih =>
    have := cost_saving M qs as a
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

end JCA.RigidBits.Tiny
