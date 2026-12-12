import JCA.RigidBits.Variables
import JCA.RigidCode.RuleInput

namespace JCA.RigidBits
open Chains Turing
open RigidCode (question cost)

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (T : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

/-- A symbol whose output marker has index i costs 3i+18 bits. -/
def bitCost (a : A) := 3 * (cost T qs as a / 2)

theorem twice_bitCost (a : A) : 2 * bitCost T qs as a = 3 * cost T qs as a := by
  unfold bitCost RigidCode.cost RigidCode.charge
  omega

theorem cost_range (a : A) :
    18 ≤ bitCost T qs as a ∧ bitCost T qs as a ≤
      3 * RigidCode.expansion qs.items.length as.items.length := by
  have := RigidCode.cost_range T qs as a
  have := twice_bitCost T qs as a
  omega

theorem twice_sum (w : List A) :
    2 * (w.map (bitCost T qs as)).sum = 3 * (w.map (cost T qs as)).sum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have := twice_bitCost T qs as a
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    omega

theorem question_size (w : List A) :
    (question T qs as w).writtenSize = volume (question T qs as w) + 3 := by
  rw [written_roster]
  change ([width (fields (question T qs as w)).1,width (fields (question T qs as w)).2] :
    List Nat).sum + 1 + 2 = _
  simp [volume,Nat.add_assoc]

private theorem difference (w : List A) :
    volume (question T qs as w) =
      volume (question T qs as []) + (w.map (cost T qs as)).sum := by
  have h := RigidCode.input_exact T qs as w
  rw [question_size,question_size] at h
  omega

private theorem varying (w : List A) :
    nodes ((question T qs as w).rhs true) =
      nodes ((question T qs as []).rhs true) + (w.map (cost T qs as)).sum := by
  have h := difference T qs as w
  simp only [volume,fields,width] at h
  have h₁ := (RigidCode.same T qs as w []).1
  have h₂ := (RigidCode.same T qs as w []).2.2
  have h₃ : (question T qs as w).lhs = (question T qs as []).lhs := rfl
  rw [h₁,h₂,h₃] at h
  omega

/-- Exact bit length added by a word over the blank-input problem.
    Each two new nodes cost one extra bit for a constant leaf. -/
theorem input_exact (w : List A) :
    (pack (question T qs as w)).length =
      (pack (question T qs as [])).length + (w.map (bitCost T qs as)).sum := by
  have h := varying T qs as w
  have hw := twice_extra ((question T qs as w).rhs true)
  have he := twice_extra ((question T qs as []).rhs true)
  rw [question_occurrences] at hw he
  have s := twice_sum T qs as w
  rw [size,size,difference]
  simp only [tags,fields]
  have h₂ := (RigidCode.same T qs as w []).2.2
  have h₃ : (question T qs as w).lhs = (question T qs as []).lhs := rfl
  rw [h₂,h₃]
  omega

theorem input_range (w : List A) :
    (pack (question T qs as [])).length + 18 * w.length ≤
      (pack (question T qs as w)).length ∧
    (pack (question T qs as w)).length ≤ (pack (question T qs as [])).length +
      (3 * RigidCode.expansion qs.items.length as.items.length) * w.length := by
  rw [input_exact T qs as w]
  induction w with
  | nil => simp
  | cons a w ih =>
    have := cost_range T qs as a
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_succ]
    omega

end JCA.RigidBits
