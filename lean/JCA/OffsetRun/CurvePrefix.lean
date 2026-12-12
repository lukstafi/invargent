import JCA.OffsetRun.CurveSAT
import JCA.OffsetRun.Topology

namespace JCA.OffsetRun.Curve
open Words Monadic

def prefixWork := BitRun.total 1 + satWork * (Direct.satBound 1 + 1)^4
def prefixSpace := satSpace * (Direct.satBound 1 + 1)^4

theorem compose {k l : Nat} (h : k ≤ Direct.satBound 1 * (l+1)^5) (c : Nat) :
    c * (k+1)^4 ≤ c * (Direct.satBound 1 + 1)^4 * (l+1)^20 := by
  have e : k+1 ≤ (Direct.satBound 1 + 1) * (l+1)^5 := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add h (Nat.pow_pos (Nat.succ_pos l))
  rw [Nat.mul_assoc,show 20 = 5*4 from rfl,Nat.pow_mul,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)

/-- Meter the SAT compiler after the finite prefix front end.
    The budget proof uses its output clause count. -/
@[inline] def routeWith {l : Nat} {cs : ThreeSAT.Formula Nat}
    {X : Type} {f : ThreeSAT.Formula Nat → X} {cost : Nat → Nat} {rate : Nat}
    (run : ∀ clauses, DAG.Run (f clauses) (cost clauses.length))
    (work : ∀ k, cost k ≤ rate * (k+1)^4)
    (r : DAG.Run cs (BitRun.total l)) (size : cs.length ≤ Direct.satBound 1 * (l+1)^5) :
    DAG.Run (f cs) ((BitRun.total 1 + rate * (Direct.satBound 1 + 1)^4) * (l+1)^20) :=
  let q := run r.result
  ⟨q.result,r.ticks+q.ticks,by rw [q.correct,r.correct],
    by
      have le := Nat.le_trans r.bound (Nat.le_trans (BitRun.total_degree l)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos l) (by decide : 10 ≤ 20))))
      rw [Nat.add_mul]
      exact Nat.add_le_add le (Nat.le_trans q.bound (Nat.le_trans (work _)
        (compose (by rw [r.correct]; exact size) _)))⟩

variable {S T I : Type} {rank : S → Nat} {target : T → Nat} {n : Nat}
    [DecidableEq S] [DecidableEq I] [Subsingleton (Letter rank)]
    (s : Signature target) (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n))

/-- Feed the actual metered 3-CNF to the parabolic compiler. -/
@[inline] def route {l : Nat} {cs : ThreeSAT.Formula Nat}
    (r : DAG.Run cs (BitRun.total l)) (size : cs.length ≤ Direct.satBound 1 * (l+1)^5) :
    DAG.Run (sat s cs) (prefixWork * (l+1)^20) :=
  routeWith (satRun s) sat_work r size

def prefixRun := route s (BitRun.run U mono alphabet is D C) (Direct.sat_size ..)

def prefixExecute := BitRun.record (prefixRun s U mono alphabet is D C)

variable (A : Alphabet rank) (all : ∀ a, a ∈ alphabet) (cover : ∀ i, i ∈ is)
    (targetMono : Mono target)
include A all cover targetMono

theorem prefix_reduction (symbols : List T) :
    let l := Direct.size alphabet is D C
    let out := prefixExecute s U mono alphabet is D C
    out.2 ≤ prefixWork * (l+1)^20 ∧
    out.1.size symbols ≤ symbols.length + prefixSpace * (l+1)^20 ∧
    (out.1.Yes ↔ HasPrefixAnswer U D C) := by
  intro l
  unfold prefixExecute
  refine BitRun.report (prefixRun s U mono alphabet is D C) (Nat.le_refl _)
    (fun p => p.size symbols ≤ symbols.length + prefixSpace * (l+1)^20 ∧
      (p.Yes ↔ HasPrefixAnswer U D C)) ?_
  exact ⟨Nat.le_trans (sat_size s _ symbols) (Nat.add_le_add_left
    (compose (Direct.sat_size U mono alphabet is D C) satSpace) _),
    (sat_iff s targetMono _).trans (Direct.prefix_sat U mono alphabet is D C A all cover)⟩

theorem plain_reduction (symbols : List T) :
    let l := Direct.size alphabet is D C
    let out := prefixExecute s (fun _ => False) mono alphabet is D C
    out.2 ≤ prefixWork * (l+1)^20 ∧
    out.1.size symbols ≤ symbols.length + prefixSpace * (l+1)^20 ∧
    (out.1.Yes ↔ HasAnswer D C) := by
  obtain ⟨w,z,h⟩ :=
    prefix_reduction s (fun _ => False) mono alphabet is D C A all cover targetMono symbols
  exact ⟨w,z,h.trans (Constants.plain_iff A D C).symm⟩

end JCA.OffsetRun.Curve
