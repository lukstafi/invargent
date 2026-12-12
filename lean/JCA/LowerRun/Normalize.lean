import JCA.LowerRun.Meter
import JCA.Words.Normalize

namespace JCA.LowerRun
open Words Normalize

/-- The input charges one unit per symbol occurrence and one per
    equation, including equations with two empty sides. -/
def size (es : System A X) := symbols es + es.length

variable {A X : Type}

namespace Meter

/-- The continuation is already a list, so no appended prefix has to
    be copied. Each step distinguishes the symbol, increments the
    index, creates at most three names, a gate and a list cell. -/
def suffixes (rest : List (Gate A (X ⊕ Nat))) : (i : Nat) → (e : Expr A X) →
    DAG.Run (suffix i e ++ rest) (9 * e.length + 4)
  | i, [] => ⟨.unit (.inr i) :: rest,4,rfl,Nat.le_refl _⟩
  | i, .inl a :: e =>
    let r := suffixes rest (i+1) e
    ⟨.letter a (.inr (i+1)) (.inr i) :: r.result,r.ticks + 9,
      by rw [r.correct]; rfl,by have := r.bound; rw [List.length_cons]; omega⟩
  | i, .inr x :: e =>
    let r := suffixes rest (i+1) e
    ⟨.product (.inl x) (.inr (i+1)) (.inr i) :: r.result,r.ticks + 9,
      by rw [r.correct]; rfl,by have := r.bound; rw [List.length_cons]; omega⟩

def cost (l : Nat) := 24*l + 1

private def combine (i : Nat) (e f : Expr A X) (es : System A X)
    (a : DAG.Run e.length (2*e.length+1)) (b : DAG.Run f.length (2*f.length+1))
    (tail : DAG.Run (emit (i + (a.result + 1) + (b.result + 1)) es) (cost (size es))) :
    DAG.Run (emit i ((e,f)::es)) (cost (size ((e,f)::es))) :=
    let j := i + (a.result + 1)
    let y := suffixes tail.result j f
    let x := suffixes y.result i e
    ⟨.copy (.inr i) (.inr j) :: x.result,
      a.ticks + b.ticks + tail.ticks + y.ticks + x.ticks + 12,
      by
        rw [x.correct,y.correct,tail.correct]
        simp only [j,a.correct,b.correct,emit,List.append_assoc],
      by
        have := a.bound
        have := b.bound
        have ht := tail.bound
        have := y.bound
        have := x.bound
        simp only [cost,size,symbols,List.map_cons,List.sum_cons,List.length_cons] at ht ⊢
        omega⟩

/-- Charge both length passes. The next two starting indices are
    computed before recursing on the remaining equations. -/
def normalize : (i : Nat) → (es : System A X) →
    DAG.Run (emit i es) (cost (size es))
  | _, [] => DAG.Run.unit []
  | i, (e,f) :: es =>
    let a := length e
    let b := length f
    combine i e f es a b (normalize (i + (a.result + 1) + (b.result + 1)) es)

end Meter
end JCA.LowerRun
