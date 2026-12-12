import JCA.BitRun.Widths
import JCA.BitRun.Compile
import JCA.Front.Degree

namespace JCA.BitRun
open Direct Words Monadic Polynomial

def squares (l : Nat) := (l+3) * overhead l l + 5 * formula l

/-- The logic part is quintic. The arithmetic part counts a linear
    width times a cubic number of links, plus plain word suffixes. -/
def limit (l : Nat) := volume (squares l) (copies l) (tokens l) l

private def growth : Growth (fun l => limit l + 1) := by
  simp only [limit,volume,squares,formula,overhead,rowSpan,copies,tokens,Unary.CNF.width]
  repeat' first | exact linear | exact constant _ | apply plus | apply times

set_option maxRecDepth 4096 in
theorem limit_degree (l : Nat) : limit l + 1 ≤ (limit 1 + 1) * (l+1)^5 := growth.le l

variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n))

theorem squared {l : Nat} (ts : List (Tip (Const rank) n))
    (hn : n ≤ l) (ht : ts.length ≤ l) (len : span (clauses U mono ts is D C) ≤ formula l) :
    logic (clauses U mono ts is D C) ≤ squares l := by
  rw [clauses,span_append] at len
  rw [clauses,logic_append,squares]
  apply Nat.add_le_add
  · refine Nat.le_trans (logic_short (short_choices ts U)) (Nat.mul_le_mul (by omega) ?_)
    refine Nat.le_trans (span_choices ts U) ?_
    unfold overhead
    repeat' first | exact hn | exact ht | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul
  · refine Nat.le_trans (logic_short (short_each (q := 4) (fun i => short_topology ts i _ _))) ?_
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_add_left ..) len)

theorem size_bound :
    let p := Front.prepare U mono alphabet is D C
    size p.logic p.links p.words ≤ limit (Direct.size alphabet is D C) := by
  intro p
  obtain ⟨formula,links,_,eqs,tokens⟩ := Direct.fits U mono alphabet is D C
  have small : (leaves rank alphabet n).length ≤ alphabet.length + n := by
    simp only [leaves,List.length_append,List.length_map,names,List.length_ofFn]
    exact Nat.add_le_add_right (List.length_filterMap_le ..) _
  exact volume_mono (squared U mono is D C _ (by unfold Direct.size; omega)
    (by unfold Direct.size; omega) formula) links tokens eqs

end JCA.BitRun
