import JCA.PairRun.Fixed

namespace JCA.PairRun
open Words (Signature Letter System Solvable)
variable {S A : Type} {rank : S → Nat} {m : Nat} [DecidableEq S]
    (s : Signature rank) (b : Letter rank) (mono : Monadic.Mono rank) (alphabet : List S)

def back (p : Packet rank) :=
  Front.execute (fun _ => False) mono alphabet Packet.order p.D p.C s.g b

theorem back_iff (ne : s.g ≠ b) (all : ∀ x, x ∈ alphabet) (p : Packet rank) :
    let out := back s b mono alphabet p
    out.2 ≤ Front.total 1 * (p.size alphabet+1)^10 ∧
      Direct.cells out.1.2 ≤ Direct.manyBound 1 * (p.size alphabet+1)^5 ∧
      (Solvable out.1.2 ↔ p.Yes) :=
  Front.plain_reduction mono alphabet Packet.order p.D p.C s.g b
    ⟨s.base,s.a,s.g.val,s.diff⟩ all Packet.cover ne

namespace Fixed

/-- The upper pass reads both rows, including the required example.
    Its output alphabet consists of the fixed unary letters g and b. -/
def restore {d : Nat} (es : System (Fin d) (Fin m)) :=
  back sig other Fixed.mono symbols (numbered sig other d es).result

theorem roundtrip {d : Nat} (es : System (Fin d) (Fin m)) :
    Solvable (restore es).1.2 ↔ Solvable es :=
  (back_iff sig other Fixed.mono symbols distinct listed _).2.2.trans (words es).1

end Fixed
end JCA.PairRun
