import JCA.BitRun.SAT
import JCA.LowerRun.Meter
import JCA.Direct.Replay

namespace JCA.BitRun.Check
open Words.ThreeSAT DAG

/-- Stop at the first cell beyond the expected length. In particular
    an oversized table cannot force a long traversal or allocation. -/
def length : (n : Nat) → (bs : List Bool) → DAG.Run (bs.length == n) (2*n + 2)
  | 0, [] => (Run.unit true).visit
  | 0, _ :: _ => (Run.unit false).visit.change (by simp)
  | _+1, [] => (Run.unit false).visit.change (by simp) |>.weaken (by omega)
  | n+1, _ :: bs => (length n bs).visit.visit.change (by simp) |>.weaken (by omega)

def expected (cs : Formula Nat) : DAG.Run (3 * cs.length) (cs.length + 2) :=
  LowerRun.Meter.step (Front.sizeRun cs) (3 * ·) 1

def sizeOK (cs : Formula Nat) (bs : List Bool) :
    DAG.Run (bs.length == 3*cs.length) (7*cs.length + 4) :=
  ((expected cs).bind (n := 2 * (3 * cs.length) + 2) (fun n => bs.length == n)
    (fun n eq => (length n bs).weaken (by rw [eq]; exact Nat.le_refl _))).weaken (by omega)

/-- Bounds check, array probe, default and sign comparison. -/
def read (t : Array Bool) (l : Literal Nat) :
    DAG.Run (Direct.Fast.readArray t l.1 == l.2) 4 :=
  (Run.unit (Direct.Fast.readArray t l.1 == l.2)).visit.visit.visit

def clauses (t : Array Bool) (cs : Formula Nat) :
    DAG.Run (Unary.CNF.accepts (Direct.Fast.readArray t) cs) (15 * cs.length + 1) :=
  (Run.all (p := fun c : Clause Nat => (Direct.Fast.readArray t c.1.1 == c.1.2) ||
    (Direct.Fast.readArray t c.2.1.1 == c.2.1.2) || (Direct.Fast.readArray t c.2.2.1 == c.2.2.2))
    (fun c => ((read t c.1).disj (read t c.2.1)).disj (read t c.2.2)) cs).weaken
      (by unfold scanCost; omega)

def correctSize (cs : Formula Nat) (bs : List Bool) (h : bs.length = 3*cs.length) :
    DAG.Run (Unary.CNF.accepts (Unary.CNF.lookup bs) cs) (30*cs.length + 3) :=
  let loaded := (LowerRun.Meter.array bs).bind
    (fun t => Unary.CNF.accepts (Direct.Fast.readArray t) cs)
    fun t _ => clauses t cs
  loaded.change (congrArg (fun v => Unary.CNF.accepts v cs) (Direct.Fast.readBits_eq bs))
    |>.weaken (by omega)

def budget (k : Nat) := 37*k + 8

def verify (cs : Formula Nat) (bs : List Bool) :
    DAG.Run (Unary.CNF.check cs bs) (budget cs.length) :=
  let test := sizeOK cs bs
  if h : test.result then
    have yes := test.correct.symm.trans h
    let r := correctSize cs bs (beq_iff_eq.mp yes)
    ⟨r.result,test.ticks+1+r.ticks,by rw [r.correct,Unary.CNF.check,yes,Bool.true_and],
      by have := test.bound; have := r.bound; unfold budget; omega⟩
  else
    ⟨false,test.ticks+1,by rw [Unary.CNF.check,← test.correct,Bool.eq_false_iff.mpr h,Bool.false_and],
      by have := test.bound; unfold budget; omega⟩

end JCA.BitRun.Check
