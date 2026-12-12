import InvarGenT.Linear.Period

namespace InvarGenT.Linear.Presburger
open Indexed

private theorem crossing {a b : Int} (h : ¬ (0 ≤ a ↔ 0 ≤ b)) :
    a ≠ b ∧ a.natAbs ≤ (a-b).natAbs := by omega

namespace QF

/-- A small solution is near zero or near a boundary. The distance
    to a boundary is measured in the units of its row. -/
def Near (p : QF) (ρ : Val) (x : Name) (z : Int) :=
  ∃ r ∈ Row.var x :: p.tests, slope x r ≠ 0 ∧
    (r.eval (assign ρ x z)).natAbs ≤ (slope x r).natAbs * p.period

theorem near_of_step (p : QF) {ρ : Val} {x : Name} {z w : Int}
    (step : (z-w).natAbs = p.period) (d : (↑p.period : Int) ∣ z-w)
    (changed : p.eval (assign ρ x z) ≠ p.eval (assign ρ x w)) :
    p.Near ρ x z := by
  apply Classical.byContradiction
  intro far
  apply changed
  apply stable _ d
  intro r m
  apply Classical.byContradiction
  intro different
  obtain ⟨ne,bound⟩ := crossing different
  rw [diff,Int.natAbs_mul,step] at bound
  apply far
  refine ⟨r,List.mem_cons_of_mem _ m,?_,bound⟩
  intro zero
  have eq := diff ρ x z w r
  rw [zero,Int.zero_mul] at eq
  exact ne (Int.sub_eq_zero.mp eq)

/-- Walk one period towards zero. Either the shorter witness works,
    or some inequality crossed zero on that step. -/
theorem small (p : QF) {ρ : Val} {x : Name} (z : Int)
    (h : p.eval (assign ρ x z)) :
    ∃ w, p.eval (assign ρ x w) ∧ p.Near ρ x w := by
  by_cases base : z.natAbs < p.period
  · refine ⟨z,h,Row.var x,List.mem_cons_self,?_,?_⟩
    · simp [slope,coefficient,Row.var]
    · rw [Row.eval_var]
      simpa [assign,slope,coefficient,Row.var] using Nat.le_of_lt base
  have pos := p.period_ne
  let w := if z < 0 then z + (p.period : Int) else z - (p.period : Int)
  have shorter : w.natAbs < z.natAbs := by unfold w; split <;> omega
  by_cases hw : p.eval (assign ρ x w)
  · exact p.small w hw
  have d : (p.period : Int) ∣ z-w := by
    unfold w
    split
    · exact ⟨-1,by rw [Int.mul_neg_one]; omega⟩
    · exact ⟨1,by rw [Int.mul_one]; omega⟩
  exact ⟨z,h,p.near_of_step (w := w) (by unfold w; split <;> omega) d
    (fun eq => hw (eq ▸ h))⟩
termination_by z.natAbs

end QF
end InvarGenT.Linear.Presburger
