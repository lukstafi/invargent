import JCA.LowerRun.Meter

namespace JCA.GroupRun.Loop
open DAG
variable {α β : Type} {n d : Nat}

/-- The first k iterations in increasing order of the index. -/
def iterate (f : Fin n → α → α) (seed : α) : (k : Nat) → k ≤ n → α
  | 0, _ => seed
  | k+1, h => f ⟨k,h⟩ (iterate f seed k (Nat.le_of_succ_le h))

def budget (n d : Nat) := n*(d+4)+1

theorem mono {n k d e : Nat} (len : n ≤ k) (body : d ≤ e) :
    budget n d ≤ budget k e :=
  Nat.add_le_add_right (Nat.mul_le_mul len (Nat.add_le_add_right body _)) _

/-- Carry the current value and meter as accumulators. The reference
    computation occurs only in the loop invariant. -/
private def go (f : Fin n → α → α) (seed : α) (meter : ∀ i x, DAG.Run (f i x) d) :
    (fuel k : Nat) → (h : k + fuel = n) →
    (v : α) → v = iterate f seed k (by omega) →
    (t : Nat) → t ≤ k*(d+4) →
    DAG.Run (iterate f seed n (Nat.le_refl _)) (budget n d)
  | 0, k, h, v, eq, t, le =>
    ⟨v,t+1,by simp only [Nat.add_zero] at h; subst k; exact eq,
      by simp only [Nat.add_zero] at h; subst k; exact Nat.succ_le_succ le⟩
  | fuel+1, k, h, v, eq, t, le =>
    let i : Fin n := ⟨k,by omega⟩
    let next := meter i v
    go f seed meter fuel (k+1) (by omega) next.result
      (next.correct.trans (congrArg (f i) eq))
      (t + next.ticks + 4) (by have := next.bound; rw [Nat.succ_mul]; omega)

def run (f : Fin n → α → α) (seed : α) (meter : ∀ i x, DAG.Run (f i x) d) :
    DAG.Run (iterate f seed n (Nat.le_refl _)) (budget n d) :=
  go f seed meter n 0 (Nat.zero_add n) seed rfl 0 (Nat.zero_le _)

def mapOnto (f : Fin n → α) (meter : ∀ i, DAG.Run (f i) d) (tail : List α) :
    DAG.Run ((LowerRun.indices n).map f ++ tail) (budget n (d+1)) :=
  let step := fun i t => f i :: t
  let r := run step tail (fun i t => LowerRun.Meter.step (meter i) (· :: t) 1)
  r.change (by
    suffices ∀ k h, iterate step tail k h = (LowerRun.descend n k h).map f ++ tail from this n _
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih => intro h; rw [iterate,ih]; rfl)

def flatOnto (f : Fin n → List α) (meter : ∀ i t, DAG.Run (f i ++ t) d) (tail : List α) :
    DAG.Run ((LowerRun.indices n).flatMap f ++ tail) (budget n d) :=
  let step := fun i t => f i ++ t
  let r := run step tail meter
  r.change (by
    suffices ∀ k h, iterate step tail k h = (LowerRun.descend n k h).flatMap f ++ tail from this n _
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro h
      rw [iterate,ih,LowerRun.descend,List.flatMap_cons,List.append_assoc])

end JCA.GroupRun.Loop
