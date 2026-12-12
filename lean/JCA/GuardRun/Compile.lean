import JCA.GuardRun.Number
import JCA.GuardRun.System

namespace JCA.GuardRun
open Words Normalize DAG
variable {A X B : Type}

theorem total (w : Nat) :
    creationCost w + numberCost (26*w) (32*w) (9*w) ≤ budget w := by
  simp only [creationCost,numberCost,gatherCost,rate,budget,Nat.pow_two,
    Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul,Nat.mul_one,Nat.mul_left_comm w 32 w]
  omega

variable (a b : A) (cs : CNF B) (gs : List (Guard A X B)) (es : System A X)

theorem number_limit :
    let fs := guardSystem a b cs gs es
    let w := width cs gs es
    numberCost (mass (pool fs)) (symbols fs) fs.length ≤ numberCost (26*w) (32*w) (9*w) := by
  intro fs w
  obtain ⟨n,m⟩ := guard_count a b cs gs es
  apply numberCost_mono (pool_mass a b cs gs es)
  · unfold fs w width; omega
  · unfold fs w width; omega

variable [DecidableEq A] [DecidableEq X] [DecidableEq B]

/-- Composable form of the compiler. The output contains both the
    computed namespace size and the equations indexed by that size. -/
def packedRun : Run (pack a b cs gs es) (cost cs gs es) :=
  let w := width cs gs es
  let run := (systemRun a b cs gs es).bind (n := numberCost (26*w) (32*w) (9*w))
    numbered fun fs eq =>
      (numberRun fs).weaken (by rw [eq]; exact number_limit a b cs gs es)
  run.weaken (total w)

omit [DecidableEq A] in
private theorem project_eq {n : Nat} {sys : System A (Fin n)} {p : Output A}
    (h : p = ⟨n,sys⟩) :
    cast (congrArg (fun i => System A (Fin i)) (congrArg Sigma.fst h)) p.2 = sys := by
  subst p
  rfl

/-- The same run with the namespace dimension carried in the Lean type. -/
def compile : Run (Words.number (guardSystem a b cs gs es)) (cost cs gs es) :=
  let r := packedRun a b cs gs es
  ⟨cast (congrArg (fun i => System A (Fin i)) (congrArg Sigma.fst r.correct)) r.result.2,
    r.ticks,project_eq r.correct,r.bound⟩

theorem solvable (ne : a ≠ b) :
    Solvable (compile a b cs gs es).result ↔ ∃ σ v, Guarded σ v cs gs es := by
  rw [(compile a b cs gs es).correct]
  exact numbered_guard_iff a b ne cs gs es

/-- One declaration per pool position, plus one unit per equation
    and one per occurrence on either side. -/
def cells (out : Output A) := out.1 + out.2.length + symbols out.2

theorem output_size :
    cells (packedRun a b cs gs es).result ≤ 73 * width cs gs es := by
  rw [(packedRun a b cs gs es).correct]
  obtain ⟨lengths,tokens⟩ := guard_count a b cs gs es
  obtain ⟨sameLength,sameSymbols⟩ := number_count (guardSystem a b cs gs es)
  have names := pool_bound (guardSystem a b cs gs es)
  simp only [pack,cells,width]
  omega

theorem compiled (ne : a ≠ b) :
    let run := packedRun a b cs gs es
    let w := width cs gs es
    run.ticks ≤ 12000 * (w+1)^2 ∧ cells run.result ≤ 73*w ∧
      (Solvable run.result.2 ↔ ∃ σ v, Guarded σ v cs gs es) := by
  intro run w
  refine ⟨run.bound,output_size a b cs gs es,?_⟩
  rw [run.correct]
  exact numbered_guard_iff a b ne cs gs es

end JCA.GuardRun
