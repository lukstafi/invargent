import JCA.OffsetRun.CoupledMeter
import JCA.OffsetRun.Common

namespace JCA.OffsetRun.Coupled
open Offsets Words.Normalize
open Words (Signature Gate System letters)
open GroupRun (mass fee mass_append)
variable {S A : Type} {rank : S → Nat} {m k : Nat} (s : Signature rank)

def frame (n : Nat) := footprint (k := n) (plan.key n).value + 3*n

def space (n : Nat) := 2*width n + 2 + 12*span n + 2*(span n*peak n) + 12*n

theorem glue_size (gs : Fin k → Gate A (Fin m)) :
    mass (glue gs rank) = 3*(m+k) := by
  have three (xs : List (Fin (m+k))) : (xs.map fun _ => 3).sum = 3*xs.length := by
    induction xs <;> simp [*] <;> omega
  simp only [glue,map_fee,fee,Colouring.size,three,LowerRun.indices_length]

theorem build_size (gs : List (Gate A (Fin m))) (alphabet : List S) :
    (convert (build s gs)).size alphabet = alphabet.length + frame (m+gs.length) + extras gs := by
  have old := build_exactBy s gs (plan.key (m+gs.length)).value alphabet
  simp only [written,build,buildBy,convert,preBy,post,mass_indexed,mass_append,glue_size,frame] at old ⊢
  omega

theorem exact_size (es : System A (Fin m)) (alphabet : List S) :
    (compile s es).size alphabet =
      alphabet.length + frame (extent es) + (letters es + 6*Words.variables es) := by
  rw [compile,build_size,extra_program,extra_emit]
  have e : m+(emit 0 es).length+1+(program m (emit 0 es)).length = extent es := by
    simp only [program,List.length_map,gate_count,extent]
    omega
  rw [e]

theorem allowed (es : System A (Fin m)) (alphabet : List S) :
    (compile s es).size alphabet ≤ alphabet.length + space (extent es) := by
  rw [exact_size]
  have sum := total_le _ _ (plan.le (n := extent es))
  have slots : letters es + Words.variables es ≤ extent es := by
    rw [← length_total]
    unfold extent
    omega
  unfold frame footprint space
  change labelSum (k := extent es) (plan.key (extent es)).value ≤ span (extent es)*peak (extent es) at sum
  omega

end JCA.OffsetRun.Coupled
