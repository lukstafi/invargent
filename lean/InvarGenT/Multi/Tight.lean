import InvarGenT.Multi.Family

namespace InvarGenT.Lattice.Multi.Double
open Chain

theorem lower (n k : Nat) {vs : List (Point plain)}
    (bad : (family n k).Blocker vs) : 2^k * (n+1) ≤ vs.length :=
  Nat.le_of_not_lt fun lt => bad.2 (many n k vs lt)

/-- Saturating the blocker bound forces the cell count and, when a
    residual cell remains, the minimum number of pins in either direction. -/
theorem necessary (n k : Nat) {q : Task.Plan plain} (ok : (family n k).Valid q)
    (small : q.2.length ≤ k) :
    (family n k).cells.length = k+n ∧ (0 < n → q.2.length = k) := by
  let D := family n k
  have total : (D.trim q).length + (System.residual D.cells (D.trim q)).length =
      D.cells.length := System.complement ..
  have pins := Nat.le_trans (D.trim_length q) small
  obtain ⟨vs,le,bad⟩ := D.pinned_blocker (D.trim_valid ok) (impossible n k .finiteJoins)
  obtain ⟨eq,min⟩ := budget_tight pins (Nat.le_trans (Nat.le_of_eq total) (size n k))
    (Nat.le_trans (lower n k bad) le)
  exact ⟨total.symm.trans eq,fun pos => Nat.le_antisymm small
    (Nat.le_trans (Nat.le_of_eq (min pos).symm) (D.trim_length _))⟩

/-- For every budget k and residual size n, the upper bound in
    Task.budget_blocker is attained. -/
theorem tight (n k : Nat) :
    (family n k).cells.length = k+n ∧
    (∃ q, (family n k).Valid q ∧ q.2.length ≤ k) ∧
    (∃ vs, vs.length = 2^k * (n+1) ∧ (family n k).Blocker vs) ∧
    (∀ vs, (family n k).Blocker vs → 2^k * (n+1) ≤ vs.length) := by
  have ok := valid n k
  have bound := pin_count n k
  obtain ⟨vs,le,bad⟩ := (family n k).budget_blocker ok bound (size n k)
    (impossible n k .finiteJoins)
  exact ⟨(necessary n k ok bound).1,⟨_,ok,bound⟩,
    ⟨vs,Nat.le_antisymm le (lower n k bad),bad⟩,fun _ => lower n k⟩

theorem minimum (n k : Nat) (pos : 0 < n) :
    ∃ q, (family n k).plan k = some q ∧ q.2.length = k := by
  let D := family n k
  obtain ⟨q,yes⟩ := Option.isSome_iff_exists.mp (D.plan_complete (valid n k) (pin_count n k))
  obtain ⟨ok,small,_⟩ := D.plan_sound yes
  exact ⟨q,yes,(necessary _ _ ok small).2 pos⟩

open Task (treeNodes)

theorem raised_size (t : Tree plain) : treeNodes (raise t) = treeNodes t := by
  induction t <;> simp_all [raise,treeNodes]

/-- A linear-size single comparison needs all 2^k rows. -/
theorem exponential (k : Nat) :
    (∃ e, (family 0 k).goals = [e] ∧ treeNodes e.left + treeNodes e.right = 8*k+6) ∧
    (family 0 k).cells.length = k ∧
    (∀ vs, (family 0 k).Blocker vs → 2^k ≤ vs.length) := by
  refine ⟨?_,(tight 0 k).1,fun _ bad => by simpa using lower 0 k bad⟩
  induction k with
  | zero => exact ⟨step 0 0,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨e,eq,len⟩ := ih
    refine ⟨guard e,by simp [family,wrap,eq],?_⟩
    simp only [guard,treeNodes,raised_size]
    omega

end InvarGenT.Lattice.Multi.Double
