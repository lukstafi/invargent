import JCA.OffsetRun.ShortSAT
import JCA.BitRun.Certificate

namespace JCA.OffsetRun.Output
open Monadic Words

variable {S : Type} {rank : S → Nat} [DecidableEq S] [Subsingleton (Letter rank)]
  (p : Output rank) (mono : Mono rank) (alphabet : List S)

/-- Check only the two rows. The checker needs no information about
    the input formula or how the rows were produced. -/
def verify (bs : List Bool) :=
  BitRun.verify (fun _ => False) mono alphabet [false,true] p.D p.C bs

theorem verification_work (bs : List Bool) :
    (p.verify mono alphabet bs).2 ≤ BitRun.verifyBudget 1 * (p.size alphabet + 1)^10 :=
  BitRun.verification_work (fun _ => False) mono alphabet [false,true] p.D p.C bs

private theorem rows : ∀ b : Bool, b ∈ [false,true] := by decide

variable (s : Signature rank) (all : ∀ a, a ∈ alphabet)
include s all

theorem sound {bs : List Bool} (ok : (p.verify mono alphabet bs).1) : p.Yes :=
  ⟨_,_,(BitRun.sound (fun _ => False) mono alphabet [false,true] p.D p.C
    ⟨s.base,s.a,s.g.val,s.diff⟩ all rows ok).2⟩

theorem verified :
    p.Yes ↔ ∃ bs, bs.length ≤ 3 * Direct.satBound 1 * (p.size alphabet+1)^5 ∧
      (p.verify mono alphabet bs).1 :=
  BitRun.plain_verified mono alphabet [false,true] p.D p.C
    ⟨s.base,s.a,s.g.val,s.diff⟩ all rows

end JCA.OffsetRun.Output
