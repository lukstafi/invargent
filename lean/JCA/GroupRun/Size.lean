import JCA.GroupRun.Breakdown
import JCA.GroupRun.Work

namespace JCA.GroupRun
open Groups
open Words (Signature Letter Gate System)
variable {S : Type} {rank : S → Nat} {m : Nat} (s : Signature rank) (b : Letter rank)

/-- This charges every written occurrence, even when the compiler
    shares its storage with the previous equation. -/
def overhead (n : Nat) :=
  2*count n + 3 + n*(stride n*(stride n+2*n+17)) + 10*n

private theorem combine (n w : Nat) :
    n*(w*3) + n*(w*3) + n*(w*3) + n*(w*(n+3)) + n*(w*(w+n+5)) =
      n*(w*(w+2*n+17)) := by
  simp only [← Nat.mul_add]
  congr 2
  omega

theorem build_size (alphabet : List S) (ls : List (Gate (Letter rank) (Fin m))) :
    (convert (Groups.build s b ls)).size alphabet ≤ alphabet.length + overhead (m+ls.length) := by
  let n := m+ls.length
  have m₀ := meet_mass (rank := rank) n
  have p := pins_mass s n
  have g := grouped_mass s n
  have a := agree_mass (rank := rank) n
  have t := tag_mass s b n
  have l := low_mass s ls.get
  have v := sample_mass s ls.get
  have sum := combine n (stride n)
  rw [packet_mass]
  simp only [Groups.build,convert,pre,post,lift_mass,mass_append,overhead]
  unfold n at *
  omega

theorem overhead_mono {n k : Nat} (h : n ≤ k) : overhead n ≤ overhead k := by
  simp only [overhead,count]
  repeat' first
    | exact h
    | exact stride_mono h
    | exact Nat.le_refl _
    | apply Nat.add_le_add
    | apply Nat.mul_le_mul

def space (l : Nat) := overhead (groups l)

theorem compile_size (alphabet : List S) (es : System (Letter rank) (Fin m)) :
    (compile s b es).size alphabet ≤ alphabet.length + space (Direct.cells es) := by
  apply Nat.le_trans (build_size s b alphabet _)
  apply Nat.add_le_add_left
  apply overhead_mono
  simp only [Tandem.program,List.length_map,Words.Normalize.gate_count,groups,Direct.cells]
  omega

open Polynomial in
def spaceGrowth : Growth space := by
  change Growth (fun l => space l)
  simp only [space,overhead,count,groups,stride]
  repeat' first | exact linear | exact constant _ | apply plus | apply times

set_option maxRecDepth 4096 in
theorem space_degree (l : Nat) : space l ≤ space 1 * (l+1)^5 := spaceGrowth.le l

end JCA.GroupRun
