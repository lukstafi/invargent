import JCA.OffsetRun.Fifth
import JCA.OffsetRun.Tally

namespace JCA.OffsetRun.Short
open Words (Signature)
open Words.ThreeSAT
variable {S : Type} {rank : S → Nat} (s : Signature rank)

def satBudget (k : Nat) := BitRun.Word.budget k + budget (satGroups k)
def satWork := BitRun.Word.budget 1 + budget 1 * 64^5
def satSpace := space 1 * 64^5

theorem sat_work (k : Nat) : satBudget k ≤ satWork * (k+1)^5 := by
  rw [satBudget,satWork,Nat.add_mul]
  refine Nat.add_le_add ?_ (scale work_degree 62 k)
  have e : (k+1)^2 ≤ (k+1)^5 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide : 2 ≤ 5)
  unfold BitRun.Word.budget
  omega

def words (w : GuardRun.Output Unit) := compileMode s .modular w.2
def sat (cs : Formula Nat) := words s (BitRun.Word.pack () cs)

def satRun (cs : Formula Nat) : DAG.Run (sat s cs) (satBudget cs.length) :=
  (BitRun.Word.compile () cs).bind (n := budget (satGroups cs.length)) (words s)
    fun w eq => (runMode s .modular w.2).weaken (by rw [eq,sat_extent]; exact Nat.le_refl _)

def satExecute (cs : Formula Nat) := BitRun.record (satRun s cs)

theorem sat_iff (mono : Monadic.Mono rank) (cs : Formula Nat) :
    (sat s cs).Yes ↔ Sat cs :=
  (mode_iff s .modular () mono _).trans (BitRun.Word.solvable () cs)

theorem sat_size (cs : Formula Nat) (alphabet : List S) :
    (sat s cs).size alphabet ≤ alphabet.length + satSpace * (cs.length+1)^5 := by
  refine Nat.le_trans (allowed s .modular (BitRun.Word.pack () cs).2 alphabet)
    (Nat.add_le_add_left ?_ _)
  rw [sat_extent]
  exact scale space_degree 62 _

/-- A constant and a unary constructor suffice. Additional unary constructors
    in the target do not affect the reduction. -/
theorem three_sat (mono : Monadic.Mono rank) (cs : Formula Nat) (alphabet : List S) :
    let out := satExecute s cs
    out.2 ≤ satWork * (cs.length+1)^5 ∧
    out.1.size alphabet ≤ alphabet.length + satSpace * (cs.length+1)^5 ∧
    (out.1.Yes ↔ Sat cs) := by
  unfold satExecute
  exact BitRun.report (satRun s cs) (sat_work _)
    (fun p => p.size alphabet ≤ alphabet.length + satSpace * (cs.length+1)^5 ∧ (p.Yes ↔ Sat cs))
    ⟨sat_size s cs alphabet,sat_iff s mono cs⟩

/-- Visit the n by (2n+1) grid of scalar tags instead of constructing
    its unary pattern trees. -/
def forecast (k : Nat) := measure (n := satGroups k) (Mode.modular.key (satGroups k)).value + 64*k

theorem forecast_eq (k : Nat) : forecast k = frame .modular (satGroups k) + 64*k := by
  rw [forecast,measure_eq]
  rfl

theorem forecast_exact (cs : Formula Nat) (alphabet : List S) :
    (sat s cs).size alphabet = alphabet.length + forecast cs.length := by
  have old := OffsetRun.forecast_exact s cs alphabet
  unfold OffsetRun.sat fromWords OffsetRun.forecast at old
  rw [exact_size,sat_extent] at old
  rw [forecast_eq]
  unfold sat words
  rw [mode_size,sat_extent]
  omega

theorem forecast_run (cs : Formula Nat) (alphabet : List S) :
    (satExecute s cs).1.size alphabet = alphabet.length + forecast cs.length :=
  BitRun.report_result (satRun s cs)
    (fun p => p.size alphabet = alphabet.length + forecast cs.length) (forecast_exact s cs alphabet)

end JCA.OffsetRun.Short
