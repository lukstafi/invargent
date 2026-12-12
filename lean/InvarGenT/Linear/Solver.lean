import InvarGenT.Linear.Goals

namespace InvarGenT.Linear
open Indexed Symbolic

/-- This decision filter accepts a validity obligation only after
    refuting every counterexample. A model query tries zero first,
    then the two adjacent integers. -/
def solve : Indexed.Solver
  | .counter q =>
    if prove (collect q.premises) q.goal then .unsat else .unknown
  | .model p =>
    if [0,1,-1].any (fun n : Int => model (fun _ => n) p) then .sat else .unknown

theorem trusted : Symbolic.Trusted solve := by
  constructor
  · intro q h
    simp [solve] at h
    rintro ⟨w,ρ,pre,no⟩
    cases w
    exact no (prove_sound h (collect_holds pre))
  · intro p h
    have yes : [0,1,-1].any (fun n : Int => model (fun _ => n) p) := by
      rw [solve] at h
      split at h
      · assumption
      · contradiction
    obtain ⟨n,_,valid⟩ := List.any_eq_true.mp yes
    exact ⟨(),fun _ => n,model_sound valid⟩

end InvarGenT.Linear
