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

/-- The accumulator reads only a metered step. The reference
    computation, cost bounds and seed stay out of the recursion. -/
@[nospecialize] private def go (worker : Fin n → α → α × Nat) :
    (fuel k : Nat) → k + fuel = n → α → Nat → α × Nat
  | 0, _, _, v, t => (v,t+1)
  | fuel+1, k, h, v, t =>
    let next := worker ⟨k,by omega⟩ v
    go worker fuel (k+1) (by omega) next.1 (t + next.2 + 4)

private theorem go_ok (f : Fin n → α → α) (seed : α) (meter : ∀ i x, DAG.Run (f i x) d)
    (cost : Fin n → Nat) (le : ∀ i x, cost i ≤ (meter i x).ticks + 4)
    (fuel k : Nat) (h : k + fuel = n)
    (v : α) (eq : v = iterate f seed k (by omega))
    (t : Nat) (upper : t ≤ k*(d+4)) (lo : iterate (fun i u => cost i + u) 0 k (by omega) ≤ t) :
    let out := go (fun i x => let r := meter i x; (r.result,r.ticks)) fuel k h v t
    out.1 = iterate f seed n (Nat.le_refl _) ∧ out.2 ≤ budget n d ∧
      iterate (fun i u => cost i + u) 0 n (Nat.le_refl _) ≤ out.2 := by
  induction fuel generalizing k v t with
  | zero =>
    simp only [Nat.add_zero] at h
    subst k
    exact ⟨eq,Nat.succ_le_succ upper,Nat.le_succ_of_le lo⟩
  | succ fuel ih =>
    let i : Fin n := ⟨k,by omega⟩
    exact ih (k+1) (by omega) (meter i v).result
      ((meter i v).correct.trans (congrArg (f i) eq)) (t + (meter i v).ticks + 4)
      (by have := (meter i v).bound; rw [Nat.succ_mul]; omega)
      (by rw [iterate]; have := le i v; unfold i at *; omega)

@[macro_inline] def run (f : Fin n → α → α) (seed : α) (meter : ∀ i x, DAG.Run (f i x) d) :
    DAG.Run (iterate f seed n (Nat.le_refl _)) (budget n d) :=
  let out := go (fun i x => let r := meter i x; (r.result,r.ticks)) n 0 (Nat.zero_add n) seed 0
  have ok := go_ok f seed meter (fun _ => 0) (fun _ _ => Nat.zero_le _) n 0
    (Nat.zero_add n) seed rfl 0 (Nat.zero_le _) (Nat.le_refl _)
  ⟨out.1,out.2,ok.1,ok.2.1⟩

@[macro_inline] def mapOnto (f : Fin n → α) (meter : ∀ i, DAG.Run (f i) d) (tail : List α) :
    DAG.Run ((LowerRun.indices n).map f ++ tail) (budget n (d+1)) :=
  let step := fun i t => f i :: t
  let r := run step tail (fun i t => LowerRun.Meter.step (meter i) (· :: t) 1)
  r.change (by
    suffices ∀ k h, iterate step tail k h = (LowerRun.descend n k h).map f ++ tail from this n _
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih => intro h; rw [iterate,ih]; rfl)

@[macro_inline] def flatOnto (f : Fin n → List α) (meter : ∀ i t, DAG.Run (f i ++ t) d) (tail : List α) :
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
    iterate (fun i t => cost i + t) 0 n (Nat.le_refl _) ≤ (run f seed meter).ticks :=
  (go_ok f seed meter cost le n 0 (Nat.zero_add n) seed rfl 0
    (Nat.zero_le _) (Nat.le_refl _)).2.2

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
