import JCA.SampleDAG.TapeRun

namespace JCA.SampleDAG
open LinearExamples Polynomial
open DAG (Mask Problem Bits Reader)

def bitBound (l : Nat) := limit l l l (cap l) l

def tapeBound (l : Nat) :=
  l+1 + 128 + ((bitBound l + 1) + 1 + readCost (bitBound l) (polynomial l))

private def bitGrowth : Growth bitBound :=
  let gates : Growth cap := ⟨9,cap_degree⟩
  let cell := plus (plus (plus linear linear) (times linear gates)) (constant 1)
  plus (plus gates (constant 1)) (plus (times gates cell) (times linear gates))

private def tapeGrowth : Growth tapeBound :=
  let scan := plus bitGrowth (constant 1)
  let read := plus (times (constant Reader.witnessRate) scan) (constant 1)
  let graph : Growth polynomial := ⟨73,work_degree⟩
  plus (plus (plus linear (constant 1)) (constant 128))
    (plus (plus scan (constant 1)) (plus read graph))

theorem bit_degree (l : Nat) : bitBound l ≤ bitBound 1 * (l+1)^19 := bitGrowth.le l
theorem tape_degree (l : Nat) : tapeBound l ≤ tapeBound 1 * (l+1)^73 := tapeGrowth.le l

variable {q n w r l : Nat} {rank : Fin q → Nat}
    {Q : Problem rank n w} {rows : List (Sample rank n)}

theorem limit_le (h : q + size Q rows r ≤ l) :
    limit q n (n + mass rows) (bound n w (mass rows) r) r ≤ bitBound l := by
  unfold size at h
  apply limit_mono <;> first | omega | apply bound_mono <;> omega

theorem tapeCost_le (h : q + size Q rows r ≤ l) :
    tapeCost q n w Q.assumptions.length Q.goals.length rows.length (mass rows) r ≤ tapeBound l := by
  have tape := limit_le h
  have scan := Nat.succ_le_succ tape
  unfold size at h
  apply Nat.add_le_add
  · omega
  apply Nat.add_le_add (Nat.succ_le_succ scan)
  apply Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ scan))
  apply Nat.le_trans _ (Nat.le_add_left ..)
  apply work_mono <;> first | omega | apply bound_mono <;> omega

theorem replay_work (arity : ∀ g, rank g ≤ r) (u : Mask n)
    (h : q + size Q rows r ≤ l) (s : Bits) :
    (replay arity u Q rows s).2 ≤ tapeBound 1 * (l+1)^73 :=
  Nat.le_trans (tapeRun arity u Q rows s).bound (Nat.le_trans (tapeCost_le h) (tape_degree l))

theorem accepted_bits (arity : ∀ g, rank g ≤ r) {u : Mask n}
    (h : q + size Q rows r ≤ l) {s : Bits} (ok : (replay arity u Q rows s).1) :
    s.length ≤ bitBound 1 * (l+1)^19 := by
  rw [replay_result,accepts,Bool.and_eq_true,DAG.fits_iff] at ok
  exact Nat.le_trans ok.1 (Nat.le_trans (limit_le h) (bit_degree l))

end JCA.SampleDAG
