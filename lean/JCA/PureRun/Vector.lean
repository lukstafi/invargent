import JCA.DAG.Tables
import JCA.DAG.Meter

namespace JCA.PureRun.Meter
variable {X : Type} {n d : Nat}

/-- The accumulator starts with full capacity. Charge a bounded
    worker, two counter updates, the test, array push and loop call. -/
@[nospecialize] private def loop (worker : Fin n → X × Nat) :
    (fuel i : Nat) → i+fuel=n → Array X → Nat → Array X × Nat
  | 0, _, _, a, t => (a,t+1)
  | fuel+1, i, _, a, t =>
    let r := worker ⟨i,by omega⟩
    loop worker fuel (i+1) (by omega) (a.push r.1) (t+r.2+5)

private theorem loop_ok {worker : Fin n → X × Nat} {f : Fin n → X}
    (ok : ∀ i, worker i = (f i,d)) (fuel i : Nat) (h : i+fuel=n)
    (a : Array X) (len : a.size=i)
    (acc : ∀ j (lt : j < a.size), a[j] = f ⟨j,by omega⟩) (t : Nat) :
    loop worker fuel i h a t = (Array.ofFn f,t+fuel*(d+5)+1) := by
  induction fuel generalizing i a t with
  | zero =>
    have eq : a = Array.ofFn f := by
      apply Array.ext (by rw [Array.size_ofFn]; omega)
      intro j lt _
      rw [Array.getElem_ofFn]
      exact acc j lt
    simp [loop,eq]
  | succ fuel ih =>
    let x : Fin n := ⟨i,by omega⟩
    have size : (a.push (f x)).size = i+1 := by simp [len]
    have next (j : Nat) (lt : j < (a.push (f x)).size) :
        (a.push (f x))[j] = f ⟨j,by omega⟩ := by
      rw [Array.getElem_push]
      split
      · exact acc _ _
      · have e : j = i := by omega
        subst j
        rfl
    rw [loop,ok,ih _ _ _ size next,Nat.succ_mul]
    congr 1
    omega

def vectorCost (n d : Nat) := n*(d+5)+2

/-- All runtime inputs to the loop come from the metered worker.
    The reference vector is used only in the proof. -/
@[inline] def tabulate {f : Fin n → X} (worker : Fin n → X × Nat)
    (ok : ∀ i, worker i = (f i,d)) : Vector X n × Nat :=
  let r := loop worker n 0 (Nat.zero_add n) (Array.emptyWithCapacity n) 1
  have eq := loop_ok ok n 0 (Nat.zero_add n) (Array.emptyWithCapacity n) rfl
    (by intro j lt; exact (Nat.not_lt_zero j lt).elim) 1
  (⟨r.1,by rw [show r = _ from eq]; exact Array.size_ofFn⟩,r.2)

theorem tabulate_eq {f : Fin n → X} (worker : Fin n → X × Nat)
    (ok : ∀ i, worker i = (f i,d)) :
    tabulate worker ok = (Vector.ofFn f,vectorCost n d) := by
  have eq := loop_ok ok n 0 (Nat.zero_add n) (Array.emptyWithCapacity n) rfl
    (by intro j lt; exact (Nat.not_lt_zero j lt).elim) 1
  unfold tabulate
  simp only [eq,Vector.ofFn,vectorCost]
  congr 1
  omega

end JCA.PureRun.Meter
