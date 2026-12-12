import JCA.OffsetRun.CurveMeter
import JCA.OffsetRun.Common

namespace JCA.OffsetRun.Curve
open Offsets Words.Normalize
open Words (Signature Gate System letters)
variable {S A : Type} {rank : S → Nat} {m : Nat} (s : Signature rank)

def frame (n : Nat) := footprint (k := n) (plan.key n).value

def space (n : Nat) := 2*width n + 2 + 12*span n + 2*(span n*peak n) + 9*n

theorem extra_pad (gs : List (Gate A (Fin m))) :
    extras (pad gs) = extras gs + 6*(m+1+gs.length) := by
  simp only [extras,pad,List.map_append,join_sum,List.map_map,List.map_replicate,
    Nat.mul_comm 6]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro g _
    cases g <;> rfl
  · suffices ∀ n, (List.replicate n 6).sum = n*6 from this _
    intro n
    induction n <;> simp [*,List.replicate_succ,Nat.succ_mul,Nat.add_comm]

theorem padded_size (gs : List (Gate A (Fin m))) (alphabet : List S) :
    (convert (build s gs)).size alphabet =
      alphabet.length + frame (2*(m+1+gs.length)) + (extras gs + 6*(m+1+gs.length)) := by
  rw [build,build_exactBy,extra_pad,← size gs]
  rfl

theorem exact_size (es : System A (Fin m)) (alphabet : List S) :
    (compile s es).size alphabet =
      alphabet.length + frame (groups es) + (letters es + 6*Words.variables es + 6*(extent es+1)) := by
  rw [compile,padded_size,extra_program,extra_emit]
  have e : m+(emit 0 es).length+1+1+(program m (emit 0 es)).length = extent es + 1 := by
    simp only [program,List.length_map,gate_count,extent]
    omega
  rw [e]
  rfl

theorem allowed (es : System A (Fin m)) (alphabet : List S) :
    (compile s es).size alphabet ≤ alphabet.length + space (groups es) := by
  rw [exact_size]
  have sum := total_le _ _ (plan.le (n := groups es))
  have slots : letters es + Words.variables es ≤ extent es := by
    rw [← length_total]
    unfold extent
    omega
  have := show groups es = 2*(extent es+1) from rfl
  unfold frame footprint space
  change labelSum (k := groups es) (plan.key (groups es)).value ≤ span (groups es)*peak (groups es) at sum
  omega

end JCA.OffsetRun.Curve
