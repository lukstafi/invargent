import JCA.GroupRun.Measured
import JCA.Front.Compiler

namespace JCA.GroupRun
open Words (Signature Letter System Solvable)
variable {S : Type} {rank : S → Nat} {m : Nat} [DecidableEq S]
    (s : Signature rank) (b : Letter rank) (mono : Monadic.Mono rank) (alphabet : List S)

def back (p : Packet rank) :=
  Front.execute (fun _ => False) mono alphabet Packet.order p.D p.C s.g b

variable (diff : s.g ≠ b) (all : ∀ x, x ∈ alphabet)
include diff all

/-- The three fixed indices form a complete listing for the deterministic
    upper reduction. Charge this pass against the packet's unfolded size. -/
theorem back_iff (p : Packet rank) :
    let out := back s b mono alphabet p
    out.2 ≤ Front.total 1 * (p.size alphabet+1)^10 ∧
      Direct.cells out.1.2 ≤ Direct.manyBound 1 * (p.size alphabet+1)^5 ∧
      (Solvable out.1.2 ↔ p.Yes) :=
  Front.plain_reduction mono alphabet Packet.order p.D p.C s.g b
    ⟨s.base,s.a,s.g.val,s.diff⟩ all Packet.cover diff

theorem roundtrip (es : System (Letter rank) (Fin m)) :
    Solvable (back s b mono alphabet (run s b es).result).1.2 ↔ Solvable es :=
  (back_iff s b mono alphabet diff all _).2.2.trans (measured s b mono diff alphabet es).1

end JCA.GroupRun
