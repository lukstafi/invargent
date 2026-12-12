import JCA.GroupRun.Eliminate
import JCA.GroupRun.Unfold

namespace JCA.GroupRun.Flat
open Words (Signature Letter)
open Eliminate (spaceFactor workFactor)

def fullFactor := workFactor + 8*spaceFactor + 11

private theorem full_bound {l t p u : Nat} (t₀ : t ≤ workFactor*(l+1)^15)
    (p₀ : p ≤ spaceFactor*(l+1)^25) (u₀ : u ≤ 8*p + 11) :
    t + u ≤ fullFactor*(l+1)^25 := by
  have h : t ≤ workFactor*(l+1)^25 := Nat.le_trans t₀
    (Nat.mul_le_mul_left workFactor (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))
  have pos : 1 ≤ (l+1)^25 := Nat.pow_pos (Nat.succ_pos _)
  rw [fullFactor,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 8]
  omega

variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S] [DecidableEq I]
    (s : Signature rank) (b : Letter rank) (U : Fin n → Prop) [DecidablePred U]
    (mono : Monadic.Mono rank) (alphabet : List S) (is : List I)
    (D C : I → Constraint rank (Fin n))

/-- Include the cost of writing every letter after prefix elimination. -/
def execute : DAG.Run (encode mono (compile s b (Direct.many U mono alphabet is D C s.g b)))
    (fullFactor*(Direct.size alphabet is D C + 1)^25) :=
  let out := Eliminate.execute s b U mono alphabet is D C
  let w := write mono out.1
  ⟨w.result,out.2 + w.ticks,
    by
      rw [w.correct]
      exact congrArg (encode mono) (Eliminate.execute_eq ..),
    by
      obtain ⟨time,sz⟩ := Eliminate.resources s b U mono alphabet is D C
      have h : out.1.size [] ≤ out.1.size alphabet := by
        rw [packet_mass,packet_mass,List.length_nil]
        omega
      exact full_bound time (Nat.le_trans h sz) w.bound⟩

private theorem transfer (P : Prop)
    (iff : (Eliminate.execute s b U mono alphabet is D C).1.Yes ↔ P) :
    let l := Direct.size alphabet is D C
    let r := execute s b U mono alphabet is D C
    (r.result.decode.Yes ↔ P) ∧ r.ticks ≤ fullFactor*(l+1)^25 ∧
      r.result.size alphabet ≤ spaceFactor*(l+1)^25 := by
  intro l r
  refine ⟨?_,r.bound,?_⟩
  · rw [r.correct,roundtrip,← Eliminate.execute_eq]
    exact iff
  · rw [r.correct,size_encode,← Eliminate.execute_eq]
    exact (Eliminate.resources ..).2

variable (diff : s.g ≠ b) (all : ∀ x, x ∈ alphabet) (cover : ∀ i, i ∈ is)
include diff all cover

theorem prefix_reduction :
    let l := Direct.size alphabet is D C
    let r := execute s b U mono alphabet is D C
    (r.result.decode.Yes ↔ HasPrefixAnswer U D C) ∧ r.ticks ≤ fullFactor*(l+1)^25 ∧
      r.result.size alphabet ≤ spaceFactor*(l+1)^25 :=
  transfer s b U mono alphabet is D C _
    (Eliminate.prefix_reduction s b U mono alphabet is D C diff all cover).1

theorem plain_reduction :
    let l := Direct.size alphabet is D C
    let r := execute s b (fun _ => False) mono alphabet is D C
    (r.result.decode.Yes ↔ HasAnswer D C) ∧ r.ticks ≤ fullFactor*(l+1)^25 ∧
      r.result.size alphabet ≤ spaceFactor*(l+1)^25 :=
  transfer s b (fun _ => False) mono alphabet is D C _
    (Eliminate.plain_reduction s b mono alphabet is D C diff all cover).1

end JCA.GroupRun.Flat
