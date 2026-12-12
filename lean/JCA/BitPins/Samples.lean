import JCA.BitPins.Signature
import JCA.Partition.Instance
import JCA.Maximal.BitSamples

namespace JCA.BitPins
open Pattern LinearExamples
open Partition (Instance names names_size names_nd mem_names)
variable {S : Type} {rank : S → Nat}

/-- The least number of bits in which 1 through n can be written. -/
def depth (n : Nat) := if n = 0 then 0 else n.log2 + 1

theorem depth_iff (n k : Nat) : depth n ≤ k ↔ n < 2^k := by
  by_cases h : n = 0
  · subst n; simp [depth,Nat.two_pow_pos]
  · rw [depth,if_neg h]
    exact Nat.log2_lt h

theorem depth_le (n : Nat) : depth n ≤ n := (depth_iff ..).mpr Nat.lt_two_pow_self

abbrev Bit (R : Instance) := Fin (depth R.inputs.length)
abbrev Example (rank : S → Nat) (R : Instance) := R.Var → Pattern rank R.Var

variable (M : Markers rank) (R : Instance)

def bit (i : Bit R) (x : R.Var) := (x.val+1).testBit i.val

theorem fits (x : R.Var) (hx : R.U x) : x.val+1 < 2^depth R.inputs.length :=
  Nat.lt_of_le_of_lt hx ((depth_iff ..).mp (Nat.le_refl _))

theorem nonzero (x : R.Var) (hx : R.U x) : ∃ i, bit R i x = true := by
  apply Classical.byContradiction
  intro none
  have eq : x.val+1 = 0 := by
    apply Maximal.Samples.Bits.same_bits (fits R x hx) (Nat.two_pow_pos _)
    intro i
    rw [Nat.zero_testBit]
    exact Bool.eq_false_iff.mpr fun e => none ⟨i,e⟩
  omega

theorem separate (x y : R.Var) (hx : R.U x) (hy : R.U y)
    (same : ∀ i, bit R i x = bit R i y) : x = y :=
  Fin.ext (Nat.succ.inj (Maximal.Samples.Bits.same_bits (fits R x hx) (fits R y hy) same))

def complete : Example rank R := fun _ => lift M.base

/-- Inputs receive ground pins. Each output position uses its own
    coordinate as a blank name. -/
def test (i : Bit R) : Example rank R := fun x =>
  if x.val < R.inputs.length then lift (M.pin (bit R i x)) else hole x

theorem test_input (i : Bit R) (x : R.Var) (hx : R.U x) :
    test M R i x = lift (M.pin (bit R i x)) := if_pos hx

theorem test_output (i : Bit R) (x : R.Var) (hx : ¬R.U x) :
    test M R i x = hole x := if_neg hx

def samples : Samples rank R.Var R.Var :=
  complete M R :: (names (depth R.inputs.length)).map (test M R)

theorem sample_count : (samples M R).length = depth R.inputs.length + 1 := by
  rw [samples,List.length_cons,List.length_map,names_size]

theorem test_mem (i : Bit R) : test M R i ∈ samples M R :=
  .tail _ (List.mem_map.mpr ⟨i,mem_names _,rfl⟩)

theorem cases_sample (e : Example rank R) (h : e ∈ samples M R) :
    e = complete M R ∨ ∃ i, e = test M R i := by
  rcases List.mem_cons.mp h with h | h
  · exact .inl h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact .inr ⟨i,rfl⟩

def target := Plain (R.D rank) (R.C rank) (samples M R)

end JCA.BitPins
