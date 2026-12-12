import JCA.BitRun.Build

namespace JCA.BitRun
open DAG Unary Unary.CNF Unary.Guarded Words.ThreeSAT
variable {A X B : Type}

def budget (p : Nat) := 64 * (p+1)^2

theorem budget_mono {p q : Nat} (h : p ≤ q) : budget p ≤ budget q :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _)

theorem clauses_le (cs : Words.CNF B) (gs : GuardList A X B) (es : System A X) :
    Links.cost cs gs es ≤ size cs gs es := by
  have lt := Nat.le_trans (payload_length _) (build_payload cs gs es)
  rw [Links.build_size] at lt
  omega

theorem labelCost_mono {p q n : Nat} (le : p ≤ q) : labelCost p n ≤ labelCost q n := by
  unfold labelCost
  repeat' first | exact Nat.le_refl _ | exact le | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem label_limit {p n : Nat} (le : n ≤ p) :
    50 * n + labelCost p n ≤ budget p := by
  have a := Nat.mul_le_mul_left (54 * p + 13) le
  simp only [budget,labelCost,Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,
    Nat.one_mul,Nat.mul_one] at a ⊢
  omega

/-- Keep the scans generic so the compiler does not specialize the
    whole numbering routine for each choice of equality instance. -/
@[nospecialize, noinline] private def generic [DecidableEq A] [DecidableEq X] [DecidableEq B]
    (cs : Words.CNF B) (gs : GuardList A X B) (es : System A X) :
    DAG.Run (numbered (Links.build cs gs es)) (budget (size cs gs es)) :=
  let run := (Emit.build cs gs es).bind (n := labelCost (size cs gs es) (Links.cost cs gs es))
    numbered fun fs eq => (number fs).weaken (by
      rw [eq,Links.build_size]
      exact labelCost_mono (build_payload cs gs es))
  run.weaken (label_limit (clauses_le ..))

variable [Subsingleton A] [DecidableEq X] [DecidableEq B]
attribute [local instance] Guarded.letters

/-- Compute the same clause list as Links.compile. The operational
    implementation emits directly onto tails and scans for the first
    name occurrence, including structural comparisons of all suffixes. -/
@[nospecialize, noinline] def compile
    (cs : Words.CNF B) (gs : GuardList A X B) (es : System A X) :
    DAG.Run (Links.compile cs gs es) (budget (size cs gs es)) := generic cs gs es

theorem compiled (cs : Words.CNF B) (gs : GuardList A X B) (es : System A X)
    (simple : Links.Simple gs) :
    let run := compile cs gs es
    run.ticks ≤ 64 * (size cs gs es + 1)^2 ∧ run.result.length = Links.cost cs gs es ∧
    Within (3 * Links.cost cs gs es) run.result ∧
    (Words.ThreeSAT.Sat run.result ↔ ∃ σ v, Words.Guarded σ v cs gs es) := by
  intro run
  refine ⟨run.bound,?_⟩
  rw [run.correct]
  exact ⟨Links.compile_size cs gs es,Links.compile_bound cs gs es,Links.compile_iff cs gs es simple⟩

end JCA.BitRun
