import JCA.PairRun.Flat
import JCA.PairRun.Eliminate

namespace JCA.PairRun.Flat
open Words (Signature Letter)
open Eliminate (spaceFactor workFactor)

def fullFactor := workFactor + 8*spaceFactor + 7

private theorem combined {l t p u : Nat} (t₀ : t ≤ workFactor*(l+1)^15)
    (p₀ : p ≤ spaceFactor*(l+1)^25) (u₀ : u ≤ 8*p + 7) :
    t + u ≤ fullFactor*(l+1)^25 := by
  have h : t ≤ workFactor*(l+1)^25 := Nat.le_trans t₀
    (Nat.mul_le_mul_left workFactor (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))
  have pos : 1 ≤ (l+1)^25 := Nat.pow_pos (Nat.succ_pos _)
  rw [fullFactor,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 8]
  omega

variable {S T I : Type} {rank : S → Nat} {ar : T → Nat} {n : Nat}
    [DecidableEq S] [DecidableEq I] (s : Signature rank) (b : Letter rank)
    (t : Signature ar) (c : Letter ar) (U : Fin n → Prop) [DecidablePred U]
    (mono : Monadic.Mono rank) (target : Monadic.Mono ar)
    (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n))

/-- Pay for the full syntax after eliminating the prefix and changing
    the signature. -/
def execute : DAG.Run
    (encode target (compile t c (alphabet.idxOf ∘ Subtype.val)
      (Direct.many U mono alphabet is D C s.g b)))
    (fullFactor*(Direct.size alphabet is D C + 1)^25) :=
  let out := Eliminate.execute s b t c U mono alphabet is D C
  let w := write target out.1
  ⟨w.result,out.2+w.ticks,
    by rw [w.correct]; exact congrArg (encode target) (Eliminate.execute_eq ..),
    by
      obtain ⟨time,sz⟩ := Eliminate.resources s b t c U mono alphabet is D C []
      rw [List.length_nil,Nat.zero_add] at sz
      exact combined time sz w.bound⟩

private theorem transfer (letters : List T) (P : Prop)
    (iff : (Eliminate.execute s b t c U mono alphabet is D C).1.Yes ↔ P) :
    let l := Direct.size alphabet is D C
    let r := execute s b t c U mono target alphabet is D C
    (r.result.decode.Yes ↔ P) ∧ r.ticks ≤ fullFactor*(l+1)^25 ∧
      r.result.size letters ≤ letters.length + spaceFactor*(l+1)^25 := by
  intro l r
  refine ⟨?_,r.bound,?_⟩
  · rw [r.correct,roundtrip,← Eliminate.execute_eq]
    exact iff
  · rw [r.correct,size_encode,← Eliminate.execute_eq]
    exact (Eliminate.resources ..).2

variable (ne : s.g ≠ b) (diff : t.g ≠ c) (all : ∀ x, x ∈ alphabet) (cover : ∀ i, i ∈ is)
include ne diff all cover

theorem prefix_reduction (letters : List T) :
    let l := Direct.size alphabet is D C
    let r := execute s b t c U mono target alphabet is D C
    (r.result.decode.Yes ↔ HasPrefixAnswer U D C) ∧ r.ticks ≤ fullFactor*(l+1)^25 ∧
      r.result.size letters ≤ letters.length + spaceFactor*(l+1)^25 :=
  transfer s b t c U mono target alphabet is D C letters _
    (Eliminate.prefix_reduction s b t c U mono alphabet is D C ne diff target all cover letters).1

theorem plain_reduction (letters : List T) :
    let l := Direct.size alphabet is D C
    let r := execute s b t c (fun _ => False) mono target alphabet is D C
    (r.result.decode.Yes ↔ HasAnswer D C) ∧ r.ticks ≤ fullFactor*(l+1)^25 ∧
      r.result.size letters ≤ letters.length + spaceFactor*(l+1)^25 :=
  transfer s b t c (fun _ => False) mono target alphabet is D C letters _
    (Eliminate.plain_reduction s b t c mono alphabet is D C ne diff target all cover letters).1

end JCA.PairRun.Flat
