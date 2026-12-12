import JCA.BitRun.WordNames
import JCA.Front.Stream
import JCA.GuardRun.Compile

namespace JCA.BitRun.Word
open Words Normalize ThreeSAT DAG
variable {A : Type}

private def prepend (a : A) (c : Clause Nat) {cs : Formula Nat}
    (t : DAG.Run (encode a cs) (96 * cs.length + 1)) :
    DAG.Run (encode a (c :: cs)) (96 * (c :: cs).length + 1) :=
  ⟨sign a c.1.1 :: sign a c.2.1.1 :: sign a c.2.2.1 :: slack a c :: t.result,
    t.ticks+96,by rw [t.correct]; rfl,by have := t.bound; rw [List.length_cons]; omega⟩

/-- A block is three sign rows and a slack row. The fixed charge
    includes fourteen token cells and their tags, four pairs, four
    equation cells, empty tails, polarities and one input visit. -/
def emit (a : A) : (cs : Formula Nat) → DAG.Run (encode a cs) (96 * cs.length + 1)
  | [] => Run.unit []
  | c :: cs => prepend a c (emit a cs)

def numbered (es : System A Name) : GuardRun.Output A := ⟨_,Words.number es⟩

private def placed (es : System A Name) (xs : List Name) : GuardRun.Output A :=
  ⟨xs.length,es.map fun p => (Number.expr xs p.1,Number.expr xs p.2)⟩

def numbering (n s e : Nat) :=
  GuardRun.gatherCost s e + ((16*n+5)*s + 5*e + 1 + (n+1) + 1)

/-- The namespace bound comes from an explicit scan of the computed
    pool. A cast indexes the numbered equations by that measured length. -/
def numberRun (es : System A Name) :
    DAG.Run (numbered es) (numbering (pool es).length (symbols es) es.length) :=
  (GuardRun.gather es).bind (placed es) fun xs eq =>
    let n := Front.sizeRun xs
    let r := rename xs es
    ⟨⟨n.result,cast (congrArg (fun k => System A (Fin k)) n.correct.symm) r.result⟩,
      r.ticks+n.ticks+1,by
        have h : ∀ i (h : i = xs.length),
            (⟨i,cast (congrArg (fun k => System A (Fin k)) h.symm) r.result⟩ :
              GuardRun.Output A) = placed es xs := by
          rintro i rfl
          exact congrArg (fun s => (⟨xs.length,s⟩ : GuardRun.Output A)) r.correct
        exact h n.result n.correct,by
        rw [← eq]
        exact Nat.add_le_add_right (Nat.add_le_add r.bound n.bound) _⟩

def budget (k : Nat) := 2500 * (k+1)^2

theorem budget_mono {p q : Nat} (h : p ≤ q) : budget p ≤ budget q :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _)

theorem number_bound (a : A) (cs : Formula Nat) :
    let es := encode a cs
    numbering (pool es).length (symbols es) es.length =
      numbering (10*cs.length) (14*cs.length) (4*cs.length) := by
  obtain ⟨m,l,v⟩ := input_counts a cs
  intro es
  unfold es
  rw [Unary.Guarded.pool_size,Normalize.length_total,m,l,v]
  congr 1
  omega

theorem total (k : Nat) :
    96*k + 1 + numbering (10*k) (14*k) (4*k) ≤ budget k := by
  simp only [numbering,GuardRun.gatherCost,budget,Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,
    Nat.mul_left_comm k 14 k,Nat.one_mul,Nat.mul_one]
  omega

def pack (a : A) (cs : Formula Nat) := numbered (encode a cs)

def compile (a : A) (cs : Formula Nat) : DAG.Run (pack a cs) (budget cs.length) :=
  let r := (emit a cs).bind (n := numbering (10*cs.length) (14*cs.length) (4*cs.length))
    numbered fun es eq => (numberRun es).weaken (by rw [eq]; exact Nat.le_of_eq (number_bound a cs))
  r.weaken (total _)

theorem output_size (a : A) (cs : Formula Nat) :
    GuardRun.cells (pack a cs) = 28 * cs.length := by
  obtain ⟨l,x,y⟩ := input_counts a cs
  obtain ⟨same,sz⟩ := number_count (encode a cs)
  unfold GuardRun.cells pack numbered
  simp only [same,sz,Unary.Guarded.pool_size,Normalize.length_total,l,x,y]
  omega

theorem solvable (a : A) (cs : Formula Nat) : Solvable (pack a cs).2 ↔ ThreeSAT.Sat cs :=
  (number_iff _).trans (word_reduction a cs)

theorem compiled (a : A) (cs : Formula Nat) :
    let r := compile a cs
    r.ticks ≤ 2500 * (cs.length+1)^2 ∧ GuardRun.cells r.result = 28 * cs.length ∧
    (Solvable r.result.2 ↔ ThreeSAT.Sat cs) := by
  intro r
  refine ⟨r.bound,?_⟩
  rw [r.correct]
  exact ⟨output_size ..,solvable ..⟩

end JCA.BitRun.Word
