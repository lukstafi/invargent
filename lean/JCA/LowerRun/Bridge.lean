import JCA.LowerRun.Fixed
import JCA.Direct.Polynomial

namespace JCA.LowerRun
open Words

variable {S X : Type} {rank : S → Nat} {n : Nat}

namespace Instance

def Thin (p : Instance rank) :=
  ∀ i, (p.D i).length + (p.C i).length ≤ 2 ∧
    Colouring.written (p.D i) + Colouring.written (p.C i) ≤ 5

theorem thin_materialize (s : Signature rank) (b : Batch (Letter rank) (Fin n)) :
    (materialize s b).Thin := by
  intro i
  have lt : i.val < (b.code.map (draw s)).length := i.isLt
  change ((b.code.map (draw s))[i.val].1).length +
      ((b.code.map (draw s))[i.val].2).length ≤ 2 ∧
    Colouring.written (b.code.map (draw s))[i.val].1 +
      Colouring.written (b.code.map (draw s))[i.val].2 ≤ 5
  simp only [List.getElem_map]
  exact small s _

def footprint (p : Instance rank) (alphabet : List S) :=
  Direct.size alphabet p.order p.D p.C

theorem footprint_le (p : Instance rank) (h : p.Thin) (alphabet : List S) :
    p.footprint alphabet ≤ 2*p.n + alphabet.length + 8*p.rows.size := by
  have bounds (is : List (Fin p.rows.size)) :
      Monadic.input is p.D p.C + Monadic.count is p.D p.C ≤ 7*is.length := by
    induction is with
    | nil => exact Nat.le_refl _
    | cons i is ih =>
      have := h i
      simp only [Monadic.input,Monadic.count,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      omega
  have info := bounds p.order
  rw [footprint,Direct.size]
  have := p.order_length
  omega

end Instance

variable (s : Signature rank) (mono : Monadic.Mono rank) (alphabet : List S)

theorem footprint [DecidableEq X] (es : System (Letter rank) X) :
    (lower s es).footprint alphabet ≤ alphabet.length + 68 + 216*size es := by
  have h : (lower s es).Thin := Instance.thin_materialize s _
  have := output_size s es
  exact Nat.le_trans (Instance.footprint_le _ h alphabet) (by omega)

theorem fixed_footprint (es : System (Letter rank) (Fin n)) :
    (fixed s es).footprint alphabet ≤ alphabet.length + 68 + 168*Direct.cells es := by
  have h : (fixed s es).Thin := Instance.thin_materialize s _
  have := fixed_size s es
  apply Nat.le_trans (Instance.footprint_le _ h alphabet)
  simp only [Direct.cells] at this ⊢
  omega

include mono

theorem measured [DecidableEq X] (es : System (Letter rank) X) :
    let r := run s es
    let p := r.result
    (HasAnswer p.D p.C ↔ Solvable es) ∧
      p.footprint alphabet ≤ alphabet.length + 68 + 216*size es ∧
      r.ticks ≤ budget 1 * (size es + 1)^2 := by
  intro r p
  refine ⟨?_,?_,Nat.le_trans r.bound (growth.le (size es))⟩
  · have eq : p = lower s es := r.correct
    rw [eq]
    exact reduction s mono es
  · rw [show p = lower s es from r.correct]
    exact footprint s alphabet es

theorem measured_fast (es : System (Letter rank) (Fin n)) :
    let r := fast s es
    let p := r.result
    (HasAnswer p.D p.C ↔ Solvable es) ∧
      p.footprint alphabet ≤ alphabet.length + 68 + 168*Direct.cells es ∧
      r.ticks ≤ 1503*Direct.cells es + 571 := by
  intro r p
  refine ⟨?_,?_,r.bound⟩
  · have eq : p = fixed s es := r.correct
    rw [eq]
    exact fixed_iff s mono es
  · rw [show p = fixed s es from r.correct]
    exact fixed_footprint s alphabet es

variable [DecidableEq S] (p : Instance rank) (a b : Letter rank)

/-- The row array and its stored order supply the inputs to the
    deterministic reduction in the other direction. -/
def back :=
  Direct.many (fun _ => False) mono alphabet p.order p.D p.C a b

theorem back_size :
    Direct.cells (back mono alphabet p a b) ≤
      Direct.manyBound 1 * (p.footprint alphabet + 1)^5 :=
  Direct.many_size _ mono alphabet p.order p.D p.C a b

include s in
theorem back_iff (all : ∀ x, x ∈ alphabet) (diff : a ≠ b) :
    Solvable (back mono alphabet p a b) ↔ HasAnswer p.D p.C :=
  Direct.plain_many mono alphabet p.order p.D p.C
    ⟨s.base,s.a,s.g.val,s.diff⟩ all p.cover a b diff

theorem roundtrip (all : ∀ x, x ∈ alphabet) (diff : a ≠ b)
    (es : System (Letter rank) (Fin n)) :
    Solvable (back mono alphabet (fast s es).result a b) ↔ Solvable es :=
  (back_iff s mono alphabet _ a b all diff).trans (measured_fast s mono alphabet es).1

end JCA.LowerRun
