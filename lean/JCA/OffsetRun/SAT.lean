import JCA.OffsetRun.Polynomial

namespace JCA.OffsetRun
open Words Words.ThreeSAT
variable {S : Type} {rank : S → Nat}

/-- Per clause, the word system has 10 slots, 4 equations and 14 tokens.
    Each of its 26 normalized gates needs two additional groups. -/
def satGroups (k : Nat) := 62*k + 1

theorem sat_extent (cs : Formula Nat) :
    extent (BitRun.Word.pack () cs).2 = satGroups cs.length := by
  obtain ⟨eqs,a,b⟩ := input_counts () cs
  obtain ⟨len,syms⟩ := number_count (encode () cs)
  unfold extent BitRun.Word.pack BitRun.Word.numbered satGroups
  simp only [len,syms,Unary.Guarded.pool_size,Normalize.length_total,a,b,eqs]
  omega

def satBudget (k : Nat) := BitRun.Word.budget k + budget (satGroups k)

def satWork := BitRun.Word.budget 1 + budget 1 * 64^8
def satSpace := space 1 * 64^8

theorem sat_work (k : Nat) : satBudget k ≤ satWork * (k+1)^8 := by
  rw [satBudget,satWork,Nat.add_mul]
  refine Nat.add_le_add ?_ (scaled budget_degree 62 k)
  have e : (k+1)^2 ≤ (k+1)^8 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide : 2 ≤ 8)
  unfold BitRun.Word.budget
  omega

theorem sat_space (k : Nat) : space (satGroups k) ≤ satSpace * (k+1)^8 :=
  scaled space_degree 62 k

variable (s : Signature rank)

def fromWords (w : GuardRun.Output Unit) := compile s w.2
def sat (cs : Formula Nat) := fromWords s (BitRun.Word.pack () cs)

theorem sat_iff (mono : Monadic.Mono rank) (cs : Formula Nat) :
    (sat s cs).Yes ↔ Sat cs :=
  (reduction s () mono _).trans (BitRun.Word.solvable () cs)

/-- The metered reduction first computes numbered one-letter equations
    and feeds their actual variable range and rows to the offset compiler. -/
def satRun (cs : Formula Nat) : DAG.Run (sat s cs) (satBudget cs.length) :=
  (BitRun.Word.compile () cs).bind (n := budget (satGroups cs.length)) (fromWords s)
    fun w eq => (run s w.2).weaken (by rw [eq,sat_extent]; exact Nat.le_refl _)

def satExecute (cs : Formula Nat) := BitRun.record (satRun s cs)

theorem sat_groups (cs : Formula Nat) : (sat s cs).n = satGroups cs.length :=
  (extent_eq s _).trans (sat_extent cs)

theorem sat_size (cs : Formula Nat) (alphabet : List S) :
    (sat s cs).size alphabet ≤ alphabet.length + satSpace * (cs.length+1)^8 := by
  refine Nat.le_trans (compile_size s (BitRun.Word.pack () cs).2 alphabet) (Nat.add_le_add_left ?_ _)
  rw [sat_extent]
  exact sat_space _

theorem three_sat (mono : Monadic.Mono rank) (cs : Formula Nat) (alphabet : List S) :
    let out := satExecute s cs
    out.2 ≤ satWork * (cs.length+1)^8 ∧
    out.1.size alphabet ≤ alphabet.length + satSpace * (cs.length+1)^8 ∧
    (out.1.Yes ↔ Sat cs) := by
  unfold satExecute
  exact BitRun.report (satRun s cs) (sat_work _)
    (fun p => p.size alphabet ≤ alphabet.length + satSpace * (cs.length+1)^8 ∧ (p.Yes ↔ Sat cs))
    ⟨sat_size s cs alphabet,sat_iff s mono cs⟩

end JCA.OffsetRun
