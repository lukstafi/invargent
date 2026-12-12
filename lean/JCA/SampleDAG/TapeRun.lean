import JCA.SampleDAG.Wire

namespace JCA.SampleDAG
open LinearExamples
open DAG (Mask Problem Bits Reader fitsRun)

variable {q n m w K r : Nat} {rank : Fin q → Nat}
    (arity : ∀ g, rank g ≤ r) (u : Mask n)
    (Q : Problem rank n w) (rows : List (Sample rank n))

def readCost (b a : Nat) := Reader.witnessRate * (b+1) + 1 + a

def parseRun (m K : Nat) (s : Bits) (len : s.length ≤ limit q n m K r) :
    DAG.Run (parseCheck u Q rows m K s)
      (readCost (limit q n m K r)
        (work n w Q.assumptions.length Q.goals.length rows.length (mass rows) K r)) :=
  let p := readWitness rank n m K s
  have lim := p.limit len
  match eq : p.parsed with
  | some (W,[]) =>
    let t := run arity W.2 u Q rows
    have le := Nat.le_of_lt_succ W.1.isLt
    ⟨t.result,p.ticks+1+t.ticks,
      by simp [parseCheck,DAG.Codec.exactly,← p.correct,eq,t.correct],
      Nat.add_le_add (Nat.succ_le_succ lim)
        (Nat.le_trans t.bound (work_mono (Nat.le_refl _) (Nat.le_refl _)
          (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) le (Nat.le_refl _)))⟩
  | none | some (_,_::_) =>
    ⟨false,p.ticks+1,by simp [parseCheck,DAG.Codec.exactly,← p.correct,eq],
      Nat.le_trans (Nat.succ_le_succ lim) (Nat.le_add_right ..)⟩

def tapeCost (q n w d c t v r : Nat) :=
  let K := bound n w v r
  let b := limit q n (n+v) K r
  t+1 + 128 + ((b+1) + 1 + readCost b (work n w d c t v K r))

/-- Total the sample sizes once and compute the two bounds. The guard
    inspects at most one bit beyond the limit, even on a longer tape.
    The fixed allowance covers the arithmetic for both bounds. -/
def tapeRun (s : Bits) : DAG.Run (accepts r u Q rows s)
    (tapeCost q n w Q.assumptions.length Q.goals.length rows.length (mass rows) r) :=
  let scan := massRun rows
  let m := n + scan.result
  let K := bound n w scan.result r
  let b := limit q n m K r
  let guard := fitsRun b s
  if h : guard.result then
    let t := parseRun arity u Q rows m K s ((DAG.fits_iff b s).mp (guard.correct ▸ h))
    ⟨t.result,scan.ticks+128+(guard.ticks+1+t.ticks),
      by rw [t.correct,accepts,← scan.correct,← guard.correct,h,Bool.true_and],
      by
        have le := Nat.add_le_add (Nat.add_le_add_right scan.bound 128)
          (Nat.add_le_add (Nat.succ_le_succ guard.bound) t.bound)
        exact Nat.le_trans le (Nat.le_of_eq (by unfold b m K; rw [scan.correct]; rfl))⟩
  else
    ⟨false,scan.ticks+128+(guard.ticks+1),
      by rw [accepts,← scan.correct,← guard.correct,Bool.eq_false_iff.mpr h,Bool.false_and],
      by
        apply Nat.add_le_add (Nat.add_le_add_right scan.bound _)
        have le : guard.ticks+1 ≤ limit q n (n + mass rows) (bound n w (mass rows) r) r + 1 + 1 :=
          Nat.le_trans (Nat.succ_le_succ guard.bound)
            (Nat.le_of_eq (by unfold b m K; rw [scan.correct]))
        exact Nat.le_trans le (Nat.le_add_right ..)⟩

def replay (s : Bits) : Bool × Nat :=
  let t := tapeRun arity u Q rows s
  (t.result,t.ticks)

theorem replay_result (s : Bits) : (replay arity u Q rows s).1 = accepts r u Q rows s :=
  (tapeRun arity u Q rows s).correct

end JCA.SampleDAG
