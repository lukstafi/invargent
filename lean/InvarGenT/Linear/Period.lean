import InvarGenT.Linear.Rows

namespace InvarGenT.Linear.Presburger
open Indexed

def assign (ρ : Val) (x : Name) (z : Int) : Val := fun y => if y = x then z else ρ y

def coefficient (x : Name) : List (Name × Int) → Int
  | [] => 0
  | (y,a) :: ts => (if y = x then a else 0) + coefficient x ts

def slope (x : Name) (r : Row) := coefficient x r.terms

def rest (x : Name) (r : Row) : Row :=
  ⟨r.constant,r.terms.filter (fun t => t.1 != x)⟩

theorem separate (ρ : Val) (x : Name) (z : Int) (r : Row) :
    r.eval (assign ρ x z) = slope x r * z + (rest x r).eval ρ := by
  have dot (ts : List (Name × Int)) :
      Row.dot (assign ρ x z) ts =
        coefficient x ts * z + Row.dot ρ (ts.filter fun t => t.1 != x) := by
    induction ts with
    | nil => simp [Row.dot,coefficient]
    | cons t ts ih =>
      obtain ⟨y,a⟩ := t
      by_cases h : y = x <;>
        simp [Row.dot,coefficient,ih,assign,h,Int.add_mul] <;> omega
  simp only [Row.eval,rest,slope,dot]
  omega

theorem diff (ρ : Val) (x : Name) (z w : Int) (r : Row) :
    r.eval (assign ρ x z) - r.eval (assign ρ x w) = slope x r * (z-w) := by
  rw [separate,separate,Int.mul_sub]; omega

/-- Divisibility by a positive integer arises when eliminating
    e.g. the existential variable in `∃ y, 2*y = x`. -/
inductive QF where
  | bool (b : Bool)
  | ge (r : Row)
  | dvd (m : Nat) (r : Row)  -- divisor m + 1
  | and (p q : QF)
  | or (p q : QF)
  | not (p : QF)
deriving Repr

namespace QF

def eval (ρ : Val) : QF → Bool
  | .bool b => b
  | .ge r => decide (0 ≤ r.eval ρ)
  | .dvd m r => decide ((↑(m+1) : Int) ∣ r.eval ρ)
  | .and p q => p.eval ρ && q.eval ρ
  | .or p q => p.eval ρ || q.eval ρ
  | .not p => !p.eval ρ

def tests : QF → Rows
  | .ge r => [r]
  | .and p q | .or p q => p.tests ++ q.tests
  | .not p => p.tests
  | _ => []

def period : QF → Nat
  | .dvd m _ => m+1
  | .and p q | .or p q => p.period.lcm q.period
  | .not p => p.period
  | _ => 1

theorem period_ne (p : QF) : p.period ≠ 0 := by
  induction p with
  | and _ _ ih jh | or _ _ ih jh => exact Nat.lcm_ne_zero ih jh
  | not _ ih => exact ih
  | _ => simp [period]

/-- Moving by a period can only change an inequality test. -/
theorem stable (p : QF) {ρ : Val} {x : Name} {z w : Int}
    (d : (↑p.period : Int) ∣ z-w)
    (h : ∀ r ∈ p.tests, r.Holds (assign ρ x z) ↔ r.Holds (assign ρ x w)) :
    p.eval (assign ρ x z) = p.eval (assign ρ x w) := by
  induction p with
  | bool => rfl
  | ge r => exact Bool.eq_iff_iff.mpr (by simpa [eval,Row.Holds] using h r (by simp [tests]))
  | dvd m r =>
    have hd : (↑(m+1) : Int) ∣ r.eval (assign ρ x z) - r.eval (assign ρ x w) := by
      rw [diff]
      exact Int.dvd_trans d (Int.dvd_mul_left ..)
    apply Bool.eq_iff_iff.mpr
    simp only [eval,decide_eq_true_iff]
    exact ⟨fun h => by simpa [Int.sub_sub_self] using Int.dvd_sub h hd,
      fun h => by simpa using Int.dvd_add hd h⟩
  | and p q ih jh | or p q ih jh =>
    have l := ih (Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_left _ _)) d)
      (fun r m => h r (List.mem_append_left _ m))
    have r := jh (Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_lcm_right _ _)) d)
      (fun r m => h r (List.mem_append_right _ m))
    simp [eval,l,r]
  | not p ih => rw [eval,eval,ih d h]

end QF
end InvarGenT.Linear.Presburger
