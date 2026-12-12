import JCA.SampleDAG.Linearity
import JCA.SampleDAG.Replay

namespace JCA.SampleDAG
open DAG (Mask Problem Bits Run scanCost)
open Polynomial

variable {S : Type} {rank : S → Nat} {n : Nat}

def linearRun (E : Sample rank n) : DAG.Run E.linear (E.size + scanCost E.size 1) :=
  let t := Run.all (p := fun i => ownName i ((DAG.graph E.data.nodes).read i))
    (fun i => Run.unit _) (DAG.Space.fin E.size).list
  ⟨t.result,E.size+t.ticks,t.correct,Nat.add_le_add_left (by simpa using t.bound) _⟩

/-- Each occurrence pays for one address, one label test and one
    list step. A row adds the empty case and one conjunction. -/
def linearCost (v t : Nat) := 3*v + 2*t + 1

def independentRun : (rows : List (Sample rank n)) →
    DAG.Run (independent rows) (linearCost (mass rows) rows.length)
  | [] => Run.unit true
  | E :: rows =>
    ((linearRun E).conj (independentRun rows)).change (by simp only [independent,List.all_cons])
      |>.weaken (by simp only [mass,List.map_cons,List.sum_cons,List.length_cons,
        linearCost,scanCost]; omega)

variable {q w r l : Nat} {sig : Fin q → Nat} (arity : ∀ g, sig g ≤ r)
    (u : Mask n) (Q : Problem sig n w) (rows : List (Sample sig n))

/-- Optionally enforce linearity before reading a witness. The plain
    matching checker is also useful on nonlinear examples. -/
def validateRun (s : Bits) :
    DAG.Run (independent rows && accepts r u Q rows s)
      (linearCost (mass rows) rows.length + 1 +
        tapeCost q n w Q.assumptions.length Q.goals.length rows.length (mass rows) r) :=
  let test := independentRun rows
  if h : test.result then
    let t := tapeRun arity u Q rows s
    ⟨t.result,test.ticks+1+t.ticks,by rw [← test.correct,h,Bool.true_and,t.correct],
      Nat.add_le_add (Nat.succ_le_succ test.bound) t.bound⟩
  else
    ⟨false,test.ticks+1,by rw [← test.correct,Bool.eq_false_iff.mpr h,Bool.false_and],
      Nat.le_trans (Nat.succ_le_succ test.bound) (Nat.le_add_right ..)⟩

def validate (s : Bits) : Bool × Nat :=
  let t := validateRun arity u Q rows s
  (t.result,t.ticks)

theorem validated (s : Bits) :
    (validate arity u Q rows s).1 ↔ independent rows ∧ (replay arity u Q rows s).1 := by
  simp only [validate,(validateRun arity u Q rows s).correct,Bool.and_eq_true,replay_result]

def checkedBound (l : Nat) := linearCost l l + 1 + tapeBound l

theorem checked_degree (l : Nat) : checkedBound l ≤ checkedBound 1 * (l+1)^73 := by
  let p := plus (plus (times (constant 3) linear) (times (constant 2) linear)) (constant 1)
  exact (plus (plus p (constant 1)) (show Growth tapeBound from ⟨73,tape_degree⟩)).le l

theorem validated_work (h : q + size Q rows r ≤ l) (s : Bits) :
    (validate arity u Q rows s).2 ≤ checkedBound 1 * (l+1)^73 := by
  refine Nat.le_trans (validateRun arity u Q rows s).bound (Nat.le_trans ?_ (checked_degree l))
  apply Nat.add_le_add _ (tapeCost_le h)
  unfold size at h
  unfold linearCost
  omega

end JCA.SampleDAG
