import Std

namespace InvarGenT.Closure

inductive Verdict where
  | proved
  | refuted
  | unknown
deriving DecidableEq, Repr

/-- The candidate order is fixed. An unsuccessful or undecided query
    drops no old bound and justifies no new one. -/
structure Search (B : Type) where
  pool : List B
  ask : List B → B → Verdict

namespace Search
variable {B : Type} [DecidableEq B] (S : Search B)

def next (old : List B) :=
  S.pool.filter fun b => decide (b ∈ old) || S.ask old b == .proved

def round : Nat → List B
  | 0 => []
  | k+1 => S.next (round k)

theorem step (n : Nat) (b : B) :
    b ∈ S.round (n+1) ↔ b ∈ S.pool ∧ (b ∈ S.round n ∨ S.ask (S.round n) b = .proved) := by
  simp [round,next]

theorem in_pool {b : B} {n : Nat} (mem : b ∈ S.round n) : b ∈ S.pool := by
  cases n with
  | zero => cases mem
  | succ n => exact ((S.step n b).mp mem).1

theorem kept {b : B} {n : Nat} (mem : b ∈ S.round n) : b ∈ S.round (n+1) :=
  (S.step n b).mpr ⟨S.in_pool mem,.inl mem⟩

theorem increasing (n : Nat) : (S.round n).Sublist (S.round (n+1)) := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n =>
    have help (b : B) (mem : b ∈ S.pool)
        (old : (decide (b ∈ S.round n) || S.ask (S.round n) b == .proved) = true) :
        (decide (b ∈ S.round (n+1)) || S.ask (S.round (n+1)) b == .proved) = true := by
      have yes : b ∈ S.round (n+1) := List.mem_filter.mpr ⟨mem,old⟩
      simp [yes]
    change (S.next (S.round n)).Sublist (S.next (S.round (n+1)))
    unfold next
    generalize S.pool = pool at help ⊢
    induction pool with
    | nil => exact .slnil
    | cons b pool ih =>
      have tail := ih (fun x mem => help x (.tail _ mem))
      rw [List.filter_cons,List.filter_cons]
      split
      · rename_i h
        rw [if_pos (help b (.head _) h)]
        exact tail.cons₂ b
      · split
        · exact tail.cons b
        · exact tail

theorem stays {n : Nat} (eq : S.next (S.round n) = S.round n) (k : Nat) :
    S.round (n+k) = S.round n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,round,ih,eq]

theorem growth {n : Nat} (different : S.next (S.round n) ≠ S.round n) :
    n+1 ≤ (S.round (n+1)).length := by
  have bigger : (S.round n).length < (S.round (n+1)).length :=
    Nat.lt_of_not_ge fun h => different ((S.increasing n).eq_of_length_le h).symm
  induction n with
  | zero => omega
  | succ n ih =>
    have old : S.next (S.round n) ≠ S.round n := by
      intro eq
      apply different
      rw [round,eq,eq]
    have lt : (S.round n).length < (S.round (n+1)).length :=
      Nat.lt_of_not_ge fun h => old ((S.increasing n).eq_of_length_le h).symm
    have := ih old lt
    omega

/-- At most one strict increase per candidate, even with repetitions
    and even when solver success is not monotone in the premises. -/
theorem fixed : S.next (S.round S.pool.length) = S.round S.pool.length := by
  apply Classical.byContradiction
  intro diff
  have h := S.growth diff
  rw [round,next] at h
  exact Nat.not_succ_le_self _ (Nat.le_trans h (List.length_filter_le _ _))

def decided (old : List B) :=
  S.pool.all fun b => decide (b ∈ old) || S.ask old b != .unknown

/-- Include the last, unchanged round in the completeness flag. -/
def close : Nat → List B → List B × Bool
  | 0, old => (old,false)
  | fuel+1, old =>
    let new := S.next old
    if new = old then (old,S.decided old)
    else
      let rest := close fuel new
      (rest.1, S.decided old && rest.2)

def solve := S.close (S.pool.length+1) []

theorem close_round (k n : Nat) :
    (S.close k (S.round n)).1 = S.round (n+k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [close]
    split
    · rename_i h; exact (S.stays h _).symm
    · change (S.close k (S.round (n+1))).1 = _
      rw [ih]
      congr 1; omega

theorem solved : S.solve.1 = S.round S.pool.length := by
  change (S.close (S.pool.length+1) (S.round 0)).1 = _
  rw [close_round,Nat.zero_add,round,S.fixed]

theorem stable : S.next S.solve.1 = S.solve.1 := by rw [S.solved,S.fixed]

end Search
end InvarGenT.Closure

namespace InvarGenT.Closure.Search
variable {B : Type} [DecidableEq B] (S : Search B)

theorem decided_last (fuel : Nat) (old : List B) (h : (S.close fuel old).2 = true) :
    S.decided (S.close fuel old).1 = true := by
  induction fuel generalizing old with
  | zero => contradiction
  | succ n ih =>
    simp only [close] at *
    split at h
    · rename_i eq
      rw [if_pos eq]; exact h
    · rename_i ne
      rw [if_neg ne]
      exact ih _ (Bool.and_eq_true _ _ |>.mp h).2

theorem full (decided : S.solve.2 = true) {b : B} (mem : b ∈ S.pool) (no : b ∉ S.solve.1) :
    S.ask S.solve.1 b = .refuted := by
  have last : S.decided S.solve.1 = true := S.decided_last _ _ decided
  have report := List.all_eq_true.mp last b mem
  have cannot : S.ask S.solve.1 b ≠ .proved := by
    intro eq
    apply no
    have yes : b ∈ S.next S.solve.1 := List.mem_filter.mpr ⟨mem,by simp [eq]⟩
    rwa [S.stable] at yes
  cases h : S.ask S.solve.1 b <;> simp_all

end InvarGenT.Closure.Search
