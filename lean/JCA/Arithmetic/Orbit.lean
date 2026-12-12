import Std

/- Rational indices use a common positive denominator d. The integers z
   and x denote the numerators, so one recursive call subtracts d from z.
   No integrality assumption on the public indices is needed. -/
namespace JCA.Arithmetic

abbrev Public := Int → Int → Int → Prop

structure Typing (P : Public) : Prop where
  guard : ∀ {d z x}, 0 < d → P d z x → 0 ≤ x
  child : ∀ {d z x}, 0 < d → P d z x → P d (z - d) (x - z - z + d)

def advance (d z x : Int) (k : Nat) : Int :=
  x - k * z - k * z + k * k * d

def walk (d z x : Int) : Nat → Int × Int
  | 0 => (z,x)
  | k+1 =>
    let (u,v) := walk d z x k
    (u - d, v - u - u + d)

variable {P : Public} {d z x : Int} {N j : Nat}

@[simp] theorem advance_zero (d z x : Int) : advance d z x 0 = x := by
  simp [advance]

theorem advance_succ (d z x : Int) (k : Nat) :
    advance d z x (k+1) = advance d z x k - (z - k*d) - (z - k*d) + d := by
  simp only [advance, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.mul_add,
    Int.mul_one, Int.one_mul]
  omega

theorem advance_child (d z x : Int) (k : Nat) :
    advance d (z - d) (x - z - z + d) k = advance d z x (k+1) := by
  rw [advance_succ]
  simp only [advance, Int.mul_sub]
  omega

theorem walk_eq (d z x : Int) (k : Nat) :
    walk d z x k = (z - k * d, advance d z x k) := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk, ih, advance_succ]
    simp only [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Prod.mk.injEq, and_true, Int.sub_sub]

theorem Typing.reach (t : Typing P) (pos : 0 < d) (h : P d z x) (k : Nat) :
    P d (z - k*d) (advance d z x k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [advance_succ, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul,
        ← Int.sub_sub]
    exact t.child pos ih

def Safe (d z x : Int) := ∀ k, 0 ≤ advance d z x k

theorem safe_iff (d z x : Int) : Safe d z x ↔ ∀ k, 0 ≤ (walk d z x k).2 := by
  simp [Safe, walk_eq]

theorem Typing.safe (t : Typing P) (pos : 0 < d) (h : P d z x) : Safe d z x :=
  fun k => t.guard pos (t.reach pos h k)

def Covers (P : Public) (N : Nat) := P 1 N ((N : Int) * N)

theorem caller_depth (N k : Nat) (e : Int) :
    advance 1 N ((N : Int)*N - e) k = ((N : Int)-k) * (N-k) - e := by
  simp only [advance, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.mul_comm]
  omega

theorem Typing.contacts (t : Typing P) (caller : Covers P N) (le : j ≤ N) :
    P 1 j ((j : Int) * j) := by
  have h := t.reach (by decide) caller (N-j)
  rw [show ((N : Int) * N) = N * N - (0 : Int) by omega, caller_depth,
      Int.mul_one, Int.ofNat_sub le, show ((N : Int) - (N - j)) = j by omega,
      Int.sub_zero] at h
  exact h

theorem square_nonneg (v : Int) : 0 ≤ v * v := by
  rcases Int.le_total 0 v with pos|neg
  · exact Int.mul_nonneg pos pos
  · simpa [Int.neg_mul, Int.mul_neg] using Int.mul_nonneg (a := -v) (b := -v) (by omega) (by omega)

theorem safe_caller (N : Nat) : Safe 1 N ((N : Int) * N) := by
  intro k
  rw [← Int.sub_zero ((N : Int) * N), caller_depth, Int.sub_zero]
  exact square_nonneg _

/-- The rejected caller passes every check strictly before N. -/
theorem late_failure (N : Nat) :
    (∀ k < N, 0 ≤ advance 1 N ((N : Int) * N - 1) k) ∧
    advance 1 N ((N : Int) * N - 1) N = -1 := by
  constructor
  · intro k lt
    rw [caller_depth]
    have pos : 0 < (N : Int) - k := by omega
    have := Int.mul_pos pos pos
    omega
  · simp [caller_depth]

theorem no_bad_caller (t : Typing P) (N : Nat) : ¬ P 1 N ((N : Int)*N - 1) := by
  intro h
  have := t.safe (by decide) h N
  rw [(late_failure N).2] at this
  omega

def Horizon (N : Nat) (d z x : Int) := ∀ k ≤ N, 0 ≤ advance d z x k

def Capped (N : Nat) : Public := fun d z x => z ≤ N*d ∧ Horizon N d z x

theorem capped_typing (N : Nat) : Typing (Capped N) where
  guard := by
    intro d z x _ h
    simpa using h.2 0 (Nat.zero_le N)
  child := by
    rintro d z x pos ⟨cap,hs⟩
    refine ⟨by omega, ?_⟩
    intro k le
    rw [advance_child]
    by_cases lt : k < N
    · exact hs _ lt
    · have : k = N := by omega
      subst k
      rw [advance_succ]
      have := hs N (Nat.le_refl _)
      omega

theorem capped_iff (pos : 0 < d) : Capped N d z x ↔ z ≤ N*d ∧ Safe d z x :=
  ⟨fun h => ⟨h.1, (capped_typing N).safe pos h⟩, fun h => ⟨h.1,fun k _ => h.2 k⟩⟩

theorem capped_covers (N : Nat) : Covers (Capped N) N :=
  (capped_iff (by decide)).2 ⟨by simp,safe_caller N⟩

end JCA.Arithmetic
