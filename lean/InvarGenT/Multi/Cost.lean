import InvarGenT.Multi.Fragments

namespace InvarGenT.Lattice.Multi

variable {α : Type}

theorem sum_budget (xs : List α) (f : α → Nat) (bound : Nat)
    (h : ∀ x ∈ xs, f x ≤ bound) : (xs.map f).sum ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun _ m => h _ (List.mem_cons_of_mem _ m)) (h _ (.head _))

namespace System

def Limited (S : System α) (w : Nat) :=
  ∀ r ∈ S.rules, r.rhs.width ≤ w

/-- All possible branching choices belong to bs. Deterministic
    consequences can involve arbitrarily many other bits. -/
def Branches (S : System α) (bs : List α) :=
  ∀ r ∈ S.rules, 1 < r.rhs.width → ∀ x ∈ r.rhs.support, x ∈ bs

variable [DecidableEq α]

def branching (S : System α) :=
  unique (S.rules.flatMap fun r => if 1 < r.rhs.width then r.rhs.support else [])

theorem branches (S : System α) : S.Branches S.branching := by
  intro r mr wide x mx
  exact (mem_unique ..).mpr (List.mem_flatMap.mpr ⟨r,mr,by rw [if_pos wide]; exact mx⟩)

/-- Count all states in the recursion tree, including unexplored siblings
    after a successful branch. This counts states, not machine steps. -/
def visits (S : System α) : Nat → Bits α → Nat
  | 0, _ => 1
  | n+1, a =>
    match S.bad a with
    | none => 1
    | some r => 1 + ((r.rhs.repair a).map fun x => visits S n (a.add x)).sum

theorem visits_bound {S : System α} {w : Nat} (pos : 0 < w)
    (limited : S.Limited w) {bs : List α} (branch : S.Branches bs) (n : Nat) (a : Bits α) :
    S.visits n a ≤ (n+1) * w^(a.pending bs) := by
  induction n generalizing a with
  | zero => rw [visits,Nat.one_mul]; exact Nat.pow_pos pos
  | succ n ih =>
    rw [visits,Nat.succ_mul]
    have positive : 0 < w^(a.pending bs) := Nat.pow_pos pos
    cases eq : S.bad a with
    | none => exact Nat.le_trans positive (Nat.le_add_left ..)
    | some r =>
      rw [Nat.add_comm (n.succ * _)]
      refine Nat.add_le_add positive ?_
      have mr := (failed eq).1
      by_cases small : (r.rhs.repair a).length ≤ 1
      · apply Nat.le_trans (sum_budget _ _ ((n+1) * w^(a.pending bs)) ?_)
        · simpa using Nat.mul_le_mul_right ((n+1) * w^(a.pending bs)) small
        · intro x _
          exact Nat.le_trans (ih _) (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right pos (a.pending_le x bs)))
      · have wide : 1 < r.rhs.width := Nat.lt_of_lt_of_le (Nat.lt_of_not_ge small)
          (r.rhs.repair_width a)
        have fewer (x) (m : x ∈ r.rhs.repair a) :
            (a.add x).pending bs < a.pending bs := by
          obtain ⟨mem,off⟩ := Circuit.repairing m
          exact Bits.decrease (branch _ mr wide x mem) off
        have nonempty : r.rhs.repair a ≠ [] := by intro h; simp [h] at small
        obtain ⟨x,mx⟩ := List.exists_mem_of_ne_nil _ nonempty
        have lt := fewer x mx
        apply Nat.le_trans (sum_budget _ _ ((n+1)*w^(a.pending bs-1)) ?_)
        · have size := Nat.le_trans (r.rhs.repair_width a) (limited _ mr)
          apply Nat.le_trans (Nat.mul_le_mul_right _ size)
          rw [Nat.mul_comm w, Nat.mul_assoc, ← Nat.pow_succ, show (a.pending bs-1).succ = a.pending bs by omega]
          exact Nat.le_refl _
        · intro y my
          exact Nat.le_trans (ih _) (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right pos (by have := fewer y my; omega)))

theorem horn_visits {S : System α} (h : S.horn) (n : Nat) (a : Bits α) :
    S.visits n a ≤ n+1 := by
  have limit : S.Limited 1 := fun _ m => of_decide_eq_true (List.all_eq_true.mp h _ m)
  simpa using visits_bound (Nat.zero_lt_succ 0) limit S.branches n a

end System
end InvarGenT.Lattice.Multi
