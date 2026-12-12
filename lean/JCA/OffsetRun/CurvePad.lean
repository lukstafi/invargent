import JCA.OffsetRun.CurvePlan
import JCA.Offsets.Reduction

namespace JCA.OffsetRun.Curve
open Offsets Wire Words
variable {S A : Type} {rank : S → Nat} {m : Nat} (gs : List (Gate A (Fin m)))

def dummy : Gate A (Fin (m+1)) := .product 0 0 0

/-- Shift the data past a fresh coordinate. Reserve one extra product
    for every group, including the fresh coordinate itself. -/
def pad := gs.map (LowerRun.rename Fin.succ) ++ List.replicate (m+1+gs.length) dummy

theorem size : m+1+(pad gs).length = 2*(m+1+gs.length) := by
  simp [pad]
  omega

theorem feasible : Gate.Feasible (pad gs) ↔ Gate.Feasible gs := by
  simp only [Gate.Feasible,Gate.All,pad,List.forall_mem_append,List.forall_mem_map]
  constructor
  · rintro ⟨v,h,_⟩
    exact ⟨v ∘ Fin.succ,fun g mem =>
      (g.rename_iff (fun x _ => x.succ) (σ := v ∘ Fin.succ) (τ := v)
        (fun _ _ => rfl)).mp (h g mem)⟩
  · rintro ⟨v,h⟩
    let u : Fin (m+1) → List A := Fin.cases [] v
    refine ⟨u,fun g mem => ?_,fun g mem => ?_⟩
    · exact (g.rename_iff (fun x _ => x.succ) (σ := v) (τ := u)
        (fun x _ => Fin.cases_succ x)).mpr (h g mem)
    · obtain rfl := (List.mem_replicate.mp mem).2
      simp [dummy,Gate.Holds,u]

theorem last (j : Fin (pad gs).length) (h : gs.length ≤ j.val) : (pad gs).get j = dummy := by
  rw [List.get_eq_getElem]
  unfold pad
  rw [List.getElem_append_right (by simpa using h),List.getElem_replicate]

/-- The low equation of each reserved product identifies its Z datum
    with coordinate zero. Its high link identifies the Y output too. -/
theorem folded (s : Signature rank) {a b}
    (lo : Holds (checks s (pad gs).get) a) (hi : Holds (sample s (pad gs).get) b)
    (i : Fin (m+1+(pad gs).length)) (h : m+1+gs.length ≤ i.val) :
    change (a (z i)) (b (y i)) = change (a (z 0)) (b (y 0)) := by
  let j : Fin (pad gs).length := ⟨i.val-(m+1),by have := i.isLt; omega⟩
  have e : Fin.natAdd (m+1) j = i := Fin.ext (by simp [j]; omega)
  have l := (Offsets.checks_iff ..).mp lo j
  have t := ((sample_iff ..).mp hi).2 j
  rw [last gs j (by simp [j]; omega)] at l t
  simp only [dummy,test,data,Pattern.eval,e] at l
  simp only [dummy,link,Holds,List.forall_mem_cons,List.not_mem_nil,false_implies,
    forall_const,Pattern.eval,e] at t
  rw [l,t.2.1]
  rfl

end JCA.OffsetRun.Curve
