import JCA.GuardRun.Number
import JCA.Unary.GuardNumber

namespace JCA.BitRun.Word
open Words Normalize ThreeSAT DAG
variable {A : Type}

abbrev Name := Var Nat

attribute [local instance high] instBEqOfDecidableEq

/-- A SAT literal costs one index comparison, one polarity comparison
    and the conjunction. A clause contains exactly three literals. -/
def literalEq (x y : Literal Nat) : DAG.Run (decide (x = y)) 3 :=
  ((Run.unit (decide (x.1 = y.1))).conj (Run.unit (decide (x.2 = y.2)))).change
    (by apply Bool.eq_iff_iff.mpr; simp [Prod.ext_iff])

def clauseEq (c d : Clause Nat) : DAG.Run (decide (c = d)) 11 :=
  ((literalEq c.1 d.1).conj
    ((literalEq c.2.1 d.2.1).conj (literalEq c.2.2 d.2.2))).change
      (by apply Bool.eq_iff_iff.mpr; simp [Prod.ext_iff])

def nameEq (x y : Name) : DAG.Run (x == y) 12 := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      exact (literalEq a b).visit.change (by apply Bool.eq_iff_iff.mpr; simp)
        |>.weaken (by decide)
    | inr b =>
      exact (Run.unit false).change (by apply Bool.eq_iff_iff.mpr; simp)
        |>.weaken (by decide)
  | inr a =>
    cases y with
    | inl b =>
      exact (Run.unit false).change (by apply Bool.eq_iff_iff.mpr; simp)
        |>.weaken (by decide)
    | inr b =>
      exact (clauseEq a b).visit.change (by apply Bool.eq_iff_iff.mpr; simp)

private def advance (x y : Name) (ys : List Name)
    (next : Unit → DAG.Run (ys.finIdxOf? x) (16*ys.length + 1)) :
    DAG.Run ((y::ys).finIdxOf? x) (16*(y::ys).length + 1) :=
    let eq := nameEq y x
    if h : eq.result then
      ⟨some ⟨0,Nat.succ_pos _⟩,eq.ticks + 3,
        by rw [List.finIdxOf?_cons,← eq.correct,if_pos h],
        by have := eq.bound; rw [List.length_cons]; omega⟩
    else
      let t := next ()
      ⟨t.result.map Fin.succ,eq.ticks + t.ticks + 4,
        by rw [List.finIdxOf?_cons,← eq.correct,if_neg h,t.correct],
        by have := eq.bound; have := t.bound; rw [List.length_cons]; omega⟩

def find (x : Name) : (xs : List Name) → DAG.Run (xs.finIdxOf? x) (16*xs.length + 1)
  | [] => Run.unit none
  | y :: ys => advance x y ys fun _ => find x ys

def word (xs : List Name) : (e : Expr A Name) →
    DAG.Run (Number.expr xs e) ((16*xs.length+5)*e.length + 1)
  | [] => Run.unit []
  | .inl a :: t => ((Run.unit (Sum.inl (β := Fin xs.length) a)).both (word xs t) List.cons).visit
      |>.weaken (by rw [List.length_cons,Nat.mul_succ]; omega)
  | .inr x :: t =>
    let put := fun i : Option (Fin xs.length) => fun tail =>
      match i with
      | some j => Sum.inr (α := A) j :: tail
      | none => tail
    ((find x xs).both (word xs t) put).visit.visit.change (by
      unfold Number.expr
      simp only [List.filterMap_cons]
      cases xs.finIdxOf? x <;> rfl) |>.weaken
        (by rw [List.length_cons,Nat.mul_succ]; omega)

def rename (xs : List Name) : (es : System A Name) →
    DAG.Run (es.map fun p => (Number.expr xs p.1,Number.expr xs p.2))
      ((16*xs.length+5) * symbols es + 5*es.length + 1)
  | [] => Run.unit []
  | (l,r) :: es =>
    let head := (word xs l).both (word xs r) Prod.mk
    (head.both (rename xs es) List.cons).visit.weaken (by
      rw [List.length_cons,show symbols ((l,r)::es) = l.length + r.length + symbols es from rfl,
        Nat.mul_add,Nat.mul_add]
      omega)

end JCA.BitRun.Word
