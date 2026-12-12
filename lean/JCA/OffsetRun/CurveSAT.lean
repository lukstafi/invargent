import JCA.OffsetRun.Fourth
import JCA.OffsetRun.Tally

namespace JCA.OffsetRun.Curve
open Words (Signature)
open Words.ThreeSAT
variable {S : Type} {rank : S → Nat} (s : Signature rank)

def total (k : Nat) := 2*(satGroups k+1)

theorem total_eq (k : Nat) : total k = 124*k+4 := by unfold total satGroups; omega

theorem sat_limit (k : Nat) : total k + 1 ≤ 124*(k+1) := by rw [total_eq]; omega

def satBudget (k : Nat) := BitRun.Word.budget k + budget (total k)
def satWork := BitRun.Word.budget 1 + budget 1 * 124^4
def satSpace := space 1 * 124^4

theorem sat_work (k : Nat) : satBudget k ≤ satWork * (k+1)^4 := by
  rw [satBudget,satWork,Nat.add_mul]
  refine Nat.add_le_add ?_ (scale work_degree (sat_limit k))
  have e : (k+1)^2 ≤ (k+1)^4 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide : 2 ≤ 4)
  unfold BitRun.Word.budget
  omega

def words (w : GuardRun.Output Unit) := compile s w.2
def sat (cs : Formula Nat) := words s (BitRun.Word.pack () cs)

def satRun (cs : Formula Nat) : DAG.Run (sat s cs) (satBudget cs.length) :=
  (BitRun.Word.compile () cs).bind (n := budget (total cs.length)) (words s)
    fun w eq => (run s w.2).weaken (by rw [eq,groups,sat_extent]; exact Nat.le_refl _)

def satExecute (cs : Formula Nat) := BitRun.record (satRun s cs)

theorem sat_iff (mono : Monadic.Mono rank) (cs : Formula Nat) :
    (sat s cs).Yes ↔ Sat cs :=
  (reduction s () mono _).trans (BitRun.Word.solvable () cs)

theorem sat_size (cs : Formula Nat) (alphabet : List S) :
    (sat s cs).size alphabet ≤ alphabet.length + satSpace * (cs.length+1)^4 := by
  refine Nat.le_trans (allowed s (BitRun.Word.pack () cs).2 alphabet)
    (Nat.add_le_add_left ?_ _)
  rw [groups,sat_extent]
  exact scale space_degree (sat_limit _)

/-- A constant and a unary constructor suffice. Additional unary constructors
    in the target do not affect the reduction. -/
theorem three_sat (mono : Monadic.Mono rank) (cs : Formula Nat) (alphabet : List S) :
    let out := satExecute s cs
    out.2 ≤ satWork * (cs.length+1)^4 ∧
    out.1.size alphabet ≤ alphabet.length + satSpace * (cs.length+1)^4 ∧
    (out.1.Yes ↔ Sat cs) := by
  unfold satExecute
  exact BitRun.report (satRun s cs) (sat_work _)
    (fun p => p.size alphabet ≤ alphabet.length + satSpace * (cs.length+1)^4 ∧ (p.Yes ↔ Sat cs))
    ⟨sat_size s cs alphabet,sat_iff s mono cs⟩

/-- Visit the n by (2n+1) grid of scalar tags instead of constructing
    its unary pattern trees. -/
def forecast (k : Nat) := measure (n := total k) (plan.key (total k)).value +
  64*k + 6*(satGroups k+1)

theorem forecast_eq (k : Nat) : forecast k = frame (total k) + 64*k + 6*(satGroups k+1) := by
  rw [forecast,measure_eq]
  rfl

theorem forecast_exact (cs : Formula Nat) (alphabet : List S) :
    (sat s cs).size alphabet = alphabet.length + forecast cs.length := by
  have old := OffsetRun.forecast_exact s cs alphabet
  unfold OffsetRun.sat fromWords OffsetRun.forecast at old
  rw [OffsetRun.exact_size,sat_extent] at old
  rw [forecast_eq]
  unfold sat words total
  rw [exact_size,groups,sat_extent]
  omega

theorem forecast_run (cs : Formula Nat) (alphabet : List S) :
    (satExecute s cs).1.size alphabet = alphabet.length + forecast cs.length :=
  BitRun.report_result (satRun s cs)
    (fun p => p.size alphabet = alphabet.length + forecast cs.length) (forecast_exact s cs alphabet)

end JCA.OffsetRun.Curve
