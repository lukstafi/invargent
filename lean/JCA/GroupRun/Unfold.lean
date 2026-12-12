import JCA.GroupRun.Flat
import JCA.GroupRun.Measured

namespace JCA.GroupRun.Flat
open Words (Signature Letter System Solvable)

variable {S : Type} {rank : S → Nat} {m : Nat} (mono : Monadic.Mono rank)

/-- Every term is an explicit list of letters followed by a leaf. -/
structure Document (rank : S → Nat) where
  n : Nat
  meet : List (Line rank (count n))
  pins : List (Line rank (count n))
  grouped : List (Line rank (count n))
  agree : List (Line rank (count n))
  sample : List (Line rank (count n))

def encode (p : Packet rank) : Document rank :=
  ⟨p.n,page mono p.meet,page mono p.pins,page mono p.grouped,page mono p.agree,
    page mono p.sample⟩

def Document.decode (d : Document rank) : Packet rank :=
  ⟨d.n,recover d.meet,recover d.pins,recover d.grouped,recover d.agree,recover d.sample⟩

theorem roundtrip (p : Packet rank) : (encode mono p).decode = p := by
  cases p
  simp [encode,Document.decode,page_roundtrip]

/-- Two leaves and the equation constructor cost three cells. -/
def weight : List (Line rank m) → Nat
  | [] => 0
  | e :: es => 3 + e.1.word.length + e.2.word.length + weight es

theorem weight_append (xs ys : List (Line rank m)) :
    weight (xs ++ ys) = weight xs + weight ys := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih => rw [List.cons_append,weight,ih,weight,← Nat.add_assoc (3 + _ + _)]

theorem weight_page (es : Constraint rank (Fin m)) : weight (page mono es) = mass es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [show page mono (e::es) = page mono es ++ [line mono e] by
      simp only [page,List.map_cons,List.reverse_cons],weight_append,ih,mass_cons]
    simp only [weight,line,fee,← Monadic.written_length mono]
    omega

def Document.size (d : Document rank) (alphabet : List S) :=
  alphabet.length + 2*count d.n + 3 + weight d.meet + weight d.pins + weight d.grouped +
    weight d.agree + weight d.sample

theorem size_encode (p : Packet rank) (alphabet : List S) :
    (encode mono p).size alphabet = p.size alphabet := by
  simp only [packet_mass,Document.size,encode,weight_page]

def write (p : Packet rank) : DAG.Run (encode mono p) (8*p.size [] + 11) :=
  let a := pageRun mono p.meet
  let b := pageRun mono p.pins
  let c := pageRun mono p.grouped
  let d := pageRun mono p.agree
  let e := pageRun mono p.sample
  ⟨⟨p.n,a.result,b.result,c.result,d.result,e.result⟩,a.ticks+b.ticks+c.ticks+d.ticks+e.ticks+6,
    by rw [a.correct,b.correct,c.correct,d.correct,e.correct]; rfl,
    by
      have := a.bound
      have := b.bound
      have := c.bound
      have := d.bound
      have := e.bound
      rw [packet_mass]
      omega⟩

def cost (l : Nat) := budget l + 8*space l + 11

theorem cost_degree (l : Nat) : cost l ≤ cost 1 * (l+1)^5 := by
  have w : budget l ≤ budget 1 * (l+1)^5 := Nat.le_trans (work_degree l) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (Nat.succ_pos l) (by decide : 3 ≤ 5)))
  have h := space_degree l
  have p : 1 ≤ (l+1)^5 := Nat.pow_pos (Nat.succ_pos _)
  rw [cost,cost,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 8]
  omega

variable (s : Signature rank) (b : Letter rank)

/-- The meter includes building the shared packet, reading every
    occurrence and writing out the full syntax. -/
def run (es : System (Letter rank) (Fin m)) :
    DAG.Run (encode mono (compile s b es)) (cost (Direct.cells es)) :=
  let r := GroupRun.run s b es
  let w := write mono r.result
  ⟨w.result,r.ticks + w.ticks,by rw [w.correct,r.correct],
    by
      have := r.bound
      have := w.bound
      have sz : r.result.size [] ≤ space (Direct.cells es) := by
        simpa using (bounds s b [] es).2
      unfold cost
      omega⟩

theorem measured (diff : s.g ≠ b) (alphabet : List S) (es : System (Letter rank) (Fin m)) :
    let r := run mono s b es
    let l := Direct.cells es
    (r.result.decode.Yes ↔ Solvable es) ∧
      r.ticks ≤ cost 1 * (l+1)^5 ∧
      r.result.size alphabet ≤ alphabet.length + space 1 * (l+1)^5 := by
  intro r l
  rw [r.correct,roundtrip,size_encode]
  exact ⟨reduction s b mono diff _,Nat.le_trans r.bound (cost_degree _),
    Nat.le_trans (compile_size ..) (Nat.add_le_add_left (space_degree _) _)⟩

end JCA.GroupRun.Flat
