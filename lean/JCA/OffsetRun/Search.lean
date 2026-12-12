import JCA.OffsetRun.Prime
import JCA.DAG.Meter

namespace JCA.OffsetRun.Primes

/-- Test all divisors from 2 through k+1. -/
def trial (p : Nat) : Nat → Bool
  | 0 => true
  | k+1 => if p % (k+2) = 0 then false else trial p k

theorem trial_ok (p k : Nat) :
    trial p k ↔ ∀ i, 1 < i → i ≤ k+1 → ¬i ∣ p := by
  induction k with
  | zero => simp [trial]; omega
  | succ k ih =>
    have eq : trial p (k+1) ↔ ¬(k+2) ∣ p ∧ trial p k := by
      rw [trial,Nat.dvd_iff_mod_eq_zero]
      split <;> simp [*]
    rw [eq,ih]
    constructor
    · rintro ⟨a,b⟩ i lo hi
      rcases Nat.eq_or_lt_of_le hi with rfl|h
      · exact a
      · exact b i lo (by omega)
    · intro h
      exact ⟨h _ (by omega) (by omega),fun i a b => h i a (by omega)⟩

theorem test_prime {p : Nat} (h : 1 < p) : trial p (p-2) ↔ Prime p := by
  rw [trial_ok,Prime,and_iff_right h]
  have eq (i : Nat) : i ≤ p-2+1 ↔ i < p := by omega
  simp only [eq]

def scan (start : Nat) : Nat → Nat
  | 0 => start
  | k+1 => if trial start (start-2) then start else scan (start+1) k

theorem scan_ok (k a : Nat) (h : 1 < a)
    (ex : ∃ p, a ≤ p ∧ p ≤ a+k ∧ Prime p) :
    a ≤ scan a k ∧ scan a k ≤ a+k ∧ Prime (scan a k) := by
  induction k generalizing a with
  | zero =>
    obtain ⟨p,lo,hi,hp⟩ := ex
    have : p = a := by omega
    simpa [this,scan] using hp
  | succ k ih =>
    rw [scan]
    split
    · rename_i e
      exact ⟨Nat.le_refl _,Nat.le_add_right ..,(test_prime h).mp e⟩
    · rename_i e
      obtain ⟨p,lo,hi,hp⟩ := ex
      have ne : a ≠ p := fun eq => e ((test_prime h).mpr (eq.symm ▸ hp))
      obtain ⟨u,v,w⟩ := ih (a+1) (by omega) ⟨p,by omega,by omega,hp⟩
      exact ⟨by omega,by omega,w⟩

def next (n : Nat) := scan (n+1) (63*n)

theorem next_ok {n : Nat} (h : 0 < n) :
    n < next n ∧ next n ≤ 64*n+1 ∧ Prime (next n) := by
  obtain ⟨p,a,b,c⟩ := interval h
  have t := scan_ok (63*n) (n+1) (by omega) ⟨p,a,by omega,c⟩
  simpa only [next,show n+1+63*n = 64*n+1 by omega] using t

private theorem trial_bound {k t : Nat} (h : t ≤ 5*k + 1) : t+5 ≤ 5*(k+1)+1 := by omega

def trialRun (p : Nat) : (k : Nat) → DAG.Run (trial p k) (5*k+1)
  | 0 => DAG.Run.unit true
  | k+1 =>
    if h : p % (k+2) = 0 then
      ⟨false,5,by rw [trial,if_pos h],by omega⟩
    else
      let r := trialRun p k
      ⟨r.result,r.ticks+5,by rw [trial,if_neg h,r.correct],trial_bound r.bound⟩
termination_by structural k => k

private theorem scan_bound {a k b t : Nat}
    (limit : b + 5 ≤ 5*(a+(k+1))+6) (rest : t ≤ k*(5*(a+1+k)+6)+1) :
    b+5+t ≤ (k+1)*(5*(a+(k+1))+6)+1 := by
  rw [show a+1+k = a+(k+1) by omega] at rest
  rw [Nat.succ_mul k]
  omega

def scanRun (a : Nat) : (k : Nat) → DAG.Run (scan a k) (k*(5*(a+k)+6)+1)
  | 0 => ⟨a,1,rfl,by omega⟩
  | k+1 =>
    let b := trialRun a (a-2)
    have limit : b.ticks + 5 ≤ 5*(a+(k+1))+6 := by have := b.bound; omega
    if h : b.result then
      ⟨a,b.ticks+5,by rw [scan,← b.correct,if_pos h],by rw [Nat.succ_mul k]; omega⟩
    else
      let r := scanRun (a+1) k
      ⟨r.result,b.ticks+5+r.ticks,by rw [scan,← b.correct,if_neg h,r.correct],
        scan_bound limit r.bound⟩

def searchCost (n : Nat) := 63*n*(5*(64*n+1)+6)+4

def search (n : Nat) : DAG.Run (next n) (searchCost n) :=
  let r := scanRun (n+1) (63*n)
  ⟨r.result,r.ticks+3,r.correct,by
    have t := r.bound
    conv at t => rhs; rw [show n+1+63*n = 64*n+1 by omega]
    unfold searchCost
    omega⟩

end JCA.OffsetRun.Primes
