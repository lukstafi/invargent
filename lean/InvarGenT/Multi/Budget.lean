import InvarGenT.Multi.Freeze

namespace InvarGenT.Lattice.Multi

theorem Circuit.endpoints {α : Type} {t : Circuit α} {e : α × α} (m : e ∈ t.graph) :
    e.1 ∈ t.support ∧ e.2 ∈ t.support := by
  induction t with
  | bit | lit => contradiction
  | both l r ih jh =>
    rcases List.mem_append.mp m with a | b
    · exact (ih a).imp (List.mem_append_left _) (List.mem_append_left _)
    · exact (jh b).imp (List.mem_append_right _) (List.mem_append_right _)
  | either l r ih jh =>
    rcases List.mem_append.mp m with inner | between
    · rcases List.mem_append.mp inner with a | b
      · exact (ih a).imp (List.mem_append_left _) (List.mem_append_left _)
      · exact (jh b).imp (List.mem_append_right _) (List.mem_append_right _)
    · obtain ⟨x,mx,m⟩ := List.mem_flatMap.mp between
      obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
      exact ⟨List.mem_append_left _ mx,List.mem_append_right _ my⟩

namespace Task
variable {p : Order} (D : Task p) {q : Plan p}

/-- Drop duplicate or unreachable cells from an arbitrary plan. -/
def trim (q : Plan p) := D.cells.filter fun c => decide (c ∈ q.2)

theorem trim_valid (valid : D.Valid q) : D.Valid (q.1,D.trim q) := by
  apply (D.valid_iff _).mpr
  intro e me
  obtain ⟨r,mr,m⟩ := List.mem_flatMap.mp me
  obtain ⟨left,right⟩ := Circuit.endpoints m
  exact (((D.valid_iff q).mp valid) e me).imp
    (fun hit => List.mem_filter.mpr ⟨D.oriented_cover q.1 _ mr _ left,decide_eq_true hit⟩)
    (fun hit => List.mem_filter.mpr ⟨D.oriented_cover q.1 _ mr _ right,decide_eq_true hit⟩)

theorem trim_length (q : Plan p) : (D.trim q).length ≤ q.2.length := by
  apply nodup_size (List.Pairwise.filter _ D.cells_nodup)
  exact fun _ m => of_decide_eq_true (List.mem_filter.mp m).2

end Task

/-- At a fixed total size M, the bound 2^k (M-k+1) is nondecreasing
    for 0 ≤ k ≤ M. Only the final two budgets give equal bounds. -/
theorem budget_bound {k l n r : Nat} (pins : l ≤ k) (cells : l + r ≤ k + n) :
    2^l * (r+1) ≤ 2^k * (n+1) := by
  induction k generalizing n with
  | zero =>
    have : l = 0 := by omega
    simp only [this,Nat.pow_zero,Nat.one_mul]
    omega
  | succ k ih =>
    by_cases same : l = k+1
    · rw [same]
      exact Nat.mul_le_mul_left _ (by omega)
    apply Nat.le_trans (ih (n:=n+1) (by omega) (by omega))
    rw [Nat.pow_succ,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    omega

theorem budget_tight {k l n r : Nat} (pins : l ≤ k) (cells : l + r ≤ k + n)
    (hit : 2^k * (n+1) ≤ 2^l * (r+1)) :
    l + r = k + n ∧ (0 < n → l = k) := by
  constructor
  · by_cases eq : l + r = k + n
    · exact eq
    have lt := budget_bound (l:=l) (r:=r+1) (k:=k) (n:=n) pins (by omega)
    rw [Nat.mul_succ] at lt
    have pos := Nat.pow_pos (a:=2) (n:=l) (by decide)
    omega
  · intro pos
    by_cases eq : l = k
    · exact eq
    cases k with
    | zero => omega
    | succ k =>
      have small := budget_bound (l:=l) (r:=r) (k:=k) (n:=n+1) (by omega) (by omega)
      rw [Nat.pow_succ,Nat.mul_assoc] at hit
      have lt := Nat.mul_lt_mul_of_pos_left (show n+1+1 < 2*(n+1) by omega)
        (Nat.pow_pos (a:=2) (n:=k) (by decide))
      omega

namespace Task
variable {p : Order} (D : Task p)

/-- A budget for freezing k out of at most k+n cells. Only pins on
    distinct reachable cells contribute to the actual proof size. -/
theorem budget_blocker {k n : Nat} {r : Reading} {q : Plan p} (valid : D.Valid q)
    (pins : q.2.length ≤ k) (cells : D.cells.length ≤ k + n) (bad : ¬ D.Solvable r) :
    ∃ vs : List (Point p), vs.length ≤ 2^k * (n+1) ∧ D.Blocker vs := by
  have count : (D.trim q).length + (System.residual D.cells (D.trim q)).length =
      D.cells.length := System.complement ..
  obtain ⟨vs,le,block⟩ := D.pinned_blocker (D.trim_valid valid) bad
  exact ⟨vs,Nat.le_trans le (budget_bound (Nat.le_trans (D.trim_length _) pins)
    (count ▸ cells)),block⟩

end Task
end InvarGenT.Lattice.Multi
