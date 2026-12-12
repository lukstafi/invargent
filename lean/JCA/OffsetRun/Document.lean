import JCA.OffsetRun.Size
import JCA.GroupRun.Unfold

namespace JCA.OffsetRun.Flat
open GroupRun.Flat GroupRun Monadic
variable {S : Type} {rank : S → Nat} (mono : Mono rank)

/-- Each entry records two finite words, each ending at a constant
    or numbered variable. The example has no conclusion to serialize. -/
structure Document (rank : S → Nat) where
  n : Nat
  premise : List (Line rank (width n))
  conclusion : List (Line rank (width n))
  exampleRow : List (Line rank (width n))

def encode (p : Output rank) : Document rank :=
  ⟨p.n,page mono p.premise,page mono p.conclusion,page mono p.exampleRow⟩

def Document.decode (p : Document rank) : Output rank :=
  ⟨p.n,recover p.premise,recover p.conclusion,recover p.exampleRow⟩

def Document.size (p : Document rank) (alphabet : List S) :=
  alphabet.length + 2*width p.n + 2 + weight p.premise + weight p.conclusion + weight p.exampleRow

theorem roundtrip (p : Output rank) : (encode mono p).decode = p := by
  cases p
  simp only [encode,Document.decode,page_roundtrip]

theorem measured (p : Output rank) (alphabet : List S) :
    (encode mono p).size alphabet = p.size alphabet := by
  simp only [encode,Document.size,weight_page,written]

def write (p : Output rank) : DAG.Run (encode mono p) (8*p.size [] + 7) :=
  let a := pageRun mono p.premise
  let b := pageRun mono p.conclusion
  let c := pageRun mono p.exampleRow
  ⟨⟨p.n,a.result,b.result,c.result⟩,a.ticks+b.ticks+c.ticks+4,
    by rw [a.correct,b.correct,c.correct]; rfl,
    by
      have := a.bound
      have := b.bound
      have := c.bound
      rw [written]
      omega⟩

theorem ticks (p : Output rank) :
    (write mono p).ticks =
      8*(mass p.premise + mass p.conclusion + mass p.exampleRow) + 7 := by
  simp only [write,page_ticks]
  omega

def serialize (r : Output rank × Nat) : Document rank × Nat :=
  let w := write mono r.1
  (w.result,r.2 + w.ticks)

theorem exact (r : Output rank × Nat) (alphabet : List S) :
    let out := serialize mono r
    out.1.decode = r.1 ∧ out.1.size alphabet = r.1.size alphabet ∧
    out.2 = r.2 + 8*(mass r.1.premise + mass r.1.conclusion + mass r.1.exampleRow) + 7 := by
  simp [serialize,(write mono r.1).correct,roundtrip,measured,ticks,Nat.add_assoc]

theorem transport (r : Output rank × Nat) (alphabet : List S) {w v l d : Nat} {P : Prop}
    (h : r.2 ≤ w*(l+1)^d ∧ r.1.size alphabet ≤ alphabet.length + v*(l+1)^d ∧ (r.1.Yes ↔ P)) :
    let out := serialize mono r
    out.2 ≤ (w+8*v+7)*(l+1)^d ∧ out.1.size alphabet ≤ alphabet.length + v*(l+1)^d ∧
      (out.1.decode.Yes ↔ P) := by
  intro out
  obtain ⟨e,size,t⟩ := exact mono r alphabet
  change out.1.decode = r.1 at e
  change out.1.size alphabet = _ at size
  rw [e,size]
  refine ⟨?_,h.2⟩
  have sz := h.2.1
  rw [written] at sz
  have := h.1
  have := Nat.pow_pos (Nat.succ_pos l) (n := d)
  unfold out
  rw [t,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 8 v]
  omega

end JCA.OffsetRun.Flat
