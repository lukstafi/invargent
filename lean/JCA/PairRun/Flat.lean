import JCA.PairRun.Measured
import JCA.GroupRun.Unfold

namespace JCA.PairRun.Flat
open GroupRun.Flat (Line page recover weight pageRun page_roundtrip weight_page page_ticks)
open Words (Signature Letter System Solvable)
variable {S A : Type} {rank : S → Nat} {m : Nat} (mono : Monadic.Mono rank)

/-- Each equation has two explicit lists of unary letters, each
    ending in its own constant or numbered coordinate. -/
structure Document (rank : S → Nat) where
  n : Nat
  meet : List (Line rank (count n))
  pins : List (Line rank (count n))
  sample : List (Line rank (count n))

def encode (p : Packet rank) : Document rank :=
  ⟨p.n,page mono p.meet,page mono p.pins,page mono p.sample⟩

def Document.decode (d : Document rank) : Packet rank :=
  ⟨d.n,recover d.meet,recover d.pins,recover d.sample⟩

def Document.size (d : Document rank) (alphabet : List S) :=
  alphabet.length + 2*count d.n + 2 + weight d.meet + weight d.pins + weight d.sample

theorem roundtrip (p : Packet rank) : (encode mono p).decode = p := by
  cases p; simp [encode,Document.decode,page_roundtrip]

theorem size_encode (p : Packet rank) (alphabet : List S) :
    (encode mono p).size alphabet = p.size alphabet := by
  simp only [packet_mass,Document.size,encode,weight_page]

def write (p : Packet rank) : DAG.Run (encode mono p) (8*p.size [] + 7) :=
  let a := pageRun mono p.meet
  let b := pageRun mono p.pins
  let c := pageRun mono p.sample
  ⟨⟨p.n,a.result,b.result,c.result⟩,a.ticks+b.ticks+c.ticks+4,
    by rw [a.correct,b.correct,c.correct]; rfl,
    by
      have := a.bound
      have := b.bound
      have := c.bound
      rw [packet_mass]
      omega⟩

theorem write_ticks (p : Packet rank) :
    (write mono p).ticks =
      8*(GroupRun.mass p.meet + GroupRun.mass p.pins + GroupRun.mass p.sample) + 7 := by
  simp only [write,page_ticks]
  omega

def cost (l : Nat) := budget l + 8*space l + 7

theorem cost_degree (l : Nat) : cost l ≤ cost 1 * (l+1)^5 := by
  have w : budget l ≤ budget 1 * (l+1)^5 :=
    Nat.le_trans (work_degree l) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (Nat.succ_pos l) (by decide : 3 ≤ 5)))
  have h := space_degree l
  have p : 1 ≤ (l+1)^5 := Nat.pow_pos (Nat.succ_pos _)
  rw [cost,cost,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 8]
  omega

variable (s : Signature rank) (b : Letter rank) (f : A → Nat)
    (d : Nat) (le : ∀ a, f a ≤ d) (lookup : Lookup f d)

/-- Charge for both compiling and traversing all occurrences to
    write the unfolded equations. -/
def run (es : System A (Fin m)) :
    DAG.Run (encode mono (compile s b f es)) (cost (Direct.cells es + d)) :=
  let r := PairRun.run s b f d le lookup es
  let w := write mono r.result
  ⟨w.result,r.ticks + w.ticks,by rw [w.correct,r.correct],
    by
      have := r.bound
      have := w.bound
      have sz : r.result.size [] ≤ space (Direct.cells es + d) := by
        simpa using (bounds s b f d le lookup [] es).2
      unfold cost
      omega⟩

theorem measured (ne : s.g ≠ b) (inj : ∀ {x y}, f x = f y → x = y)
    (alphabet : List S) (es : System A (Fin m)) :
    let r := run mono s b f d le lookup es
    let l := Direct.cells es + d
    (r.result.decode.Yes ↔ Solvable es) ∧ r.ticks ≤ cost 1 * (l+1)^5 ∧
      r.result.size alphabet ≤ alphabet.length + space 1 * (l+1)^5 := by
  intro r l
  rw [r.correct,roundtrip,size_encode]
  exact ⟨reduction s b f ne inj mono _,Nat.le_trans r.bound (cost_degree _),
    Nat.le_trans (compile_size s b f d le _ _) (Nat.add_le_add_left (space_degree _) _)⟩

end JCA.PairRun.Flat
