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

/-- Charge a per-index minimum. This count follows the actual
    accumulator through the loop, even with a changing state. -/
theorem run_min (f : Fin n → α → α) (seed : α) (meter : ∀ i x, DAG.Run (f i x) d)
    (cost : Fin n → Nat) (le : ∀ i x, cost i ≤ (meter i x).ticks + 4) :
    iterate (fun i t => cost i + t) 0 n (Nat.le_refl _) ≤ (run f seed meter).ticks := by
  suffices ∀ fuel k h v eq t upper,
      iterate (fun i u => cost i + u) 0 k (by omega) ≤ t →
      iterate (fun i u => cost i + u) 0 n (Nat.le_refl _) ≤
        (go f seed meter fuel k h v eq t upper).ticks from this n 0 _ _ _ _ _ (Nat.le_refl _)
  intro fuel
  induction fuel with
  | zero =>
    intro k h v eq t upper lo
    rw [go]
    simp only [Nat.add_zero] at h
    subst k
    exact Nat.le_succ_of_le lo
  | succ fuel ih =>
    intro k h v eq t upper lo
    rw [go]
    apply ih
    rw [iterate]
    have := le ⟨k,by omega⟩ v
    omega

theorem map_min (f : Fin n → α) (meter : ∀ i, DAG.Run (f i) d) (tail : List α) :
    4*n ≤ (mapOnto f meter tail).ticks := by
  have eq : ∀ k h, iterate (n := n) (fun _ t => 4 + t) 0 k h = 4*k := by
    intro k
    induction k <;> simp [iterate, *,Nat.mul_succ,Nat.add_comm 4 (4*_)]
  rw [← eq n (Nat.le_refl _)]
  exact run_min (fun i t => f i :: t) tail
    (fun i t => LowerRun.Meter.step (meter i) (· :: t) 1) _ (by intros; omega)

theorem flat_min (f : Fin n → List α) (meter : ∀ i t, DAG.Run (f i ++ t) d)
    (tail : List α) (w : Fin n → Nat) (le : ∀ i t, 4*w i ≤ (meter i t).ticks) :
    4 * ((LowerRun.indices n).map w).sum ≤ (flatOnto f meter tail).ticks := by
  have eq : ∀ k h, iterate (fun i t => 4*w i + t) 0 k h =
      4 * ((LowerRun.descend n k h).map w).sum := by
    intro k
    induction k <;> simp [iterate, *,LowerRun.descend,Nat.mul_add]
  apply Nat.le_trans (Nat.le_of_eq (eq n (Nat.le_refl _)).symm)
  exact run_min (fun i t => f i ++ t) tail meter _ (fun i t => Nat.le_add_right_of_le (le i t))

end JCA.GroupRun.Loop
