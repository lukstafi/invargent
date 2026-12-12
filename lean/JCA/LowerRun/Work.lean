import JCA.LowerRun.Lookup
import JCA.Polynomial

namespace JCA.LowerRun
open Words Normalize

variable {A S X : Type} {rank : S → Nat}

theorem shape (es : System A X) :
    (emit 0 es).length ≤ 3*size es ∧ (Gate.support (emit 0 es)).length ≤ 4*size es := by
  rw [gate_count,support_count,size,length_total]
  omega

theorem table_cost (n k : Nat) : tableCost n k = 396*n + 77*k + 170 := by
  simp only [tableCost,Instance.cost,width]
  omega

variable [DecidableEq X] (s : Signature rank)

/-- Readily indexable output, independent of how large the original
    space of names is. -/
def lower (es : System (Letter rank) X) : Instance rank :=
  let gs := emit 0 es
  assemble s ((Gate.support gs).length + 1) (lookup gs) gs

theorem reduction (mono : ∀ a, rank a ≤ 1) (es : System (Letter rank) X) :
    HasAnswer (lower s es).D (lower s es).C ↔ Solvable es :=
  (assemble_iff s mono (faithful (emit 0 es))).trans (normalize es)

theorem output_size (es : System (Letter rank) X) :
    (lower s es).n ≤ 6 + 16*size es ∧ (lower s es).rows.size ≤ 7 + 23*size es := by
  have info := dimensions s (lookup (emit 0 es)) (emit 0 es)
  have := shape es
  simp only [lower,width] at info ⊢
  omega

/-- All the quadratic work comes from finding names by a linear scan.
    The remaining passes are linear in the number of input tokens. -/
def budget (l : Nat) := (3*l)*(48*l+15) + 1911*l + 572

open Polynomial in
def growth : Growth budget :=
  plus (plus (times (times (constant 3) linear)
    (plus (times (constant 48) linear) (constant 15)))
    (times (constant 1911) linear)) (constant 572)

theorem degree : growth.degree = 2 := rfl

def run (es : System (Letter rank) X) : DAG.Run (lower s es) (budget (size es)) :=
  let gs := Meter.normalize 0 es
  let ids := Meter.collect gs.result
  let a := Meter.build s (Meter.find ids.result.1 ids.result.2) gs.result
  ⟨a.result,gs.ticks+ids.ticks+a.ticks+1,
    by rw [a.correct,ids.correct,gs.correct]; rfl,
    by
      obtain ⟨len,supp⟩ := shape es
      have k : gs.result.length ≤ 3*size es := by rw [gs.correct]; exact len
      have j : ids.result.1.length ≤ 4*size es := by rw [ids.correct,gs.correct]; exact supp
      have m : ids.result.2 ≤ 4*size es := by rw [ids.correct,gs.correct]; exact supp
      have scans := Nat.mul_le_mul k
        (show 3*(4*ids.result.1.length + 3) + 6 ≤ 48*size es + 15 by omega)
      have hg := gs.bound
      have := ids.bound
      have ha := a.bound
      simp only [Meter.assembleCost,table_cost] at ha
      unfold Meter.cost at hg
      unfold budget
      omega⟩

end JCA.LowerRun
