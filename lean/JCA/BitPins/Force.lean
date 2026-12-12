import JCA.BitPins.Forward

namespace JCA.BitPins
open Pattern
open Partition (Instance)

variable {S H : Type} {rank : S → Nat} {M : Markers rank} {R : Instance}
    {P : R.Var → Pattern rank H} (ok : LinearExamples.Covers (samples M R) (inst P))
include ok

theorem base_witness : inst P (fun _ => M.base) := by
  obtain ⟨g,h,ρ,e⟩ := ok _ (.head _)
  have eq : g = fun _ => M.base := funext fun x => (e x).trans (eval_lift _ _)
  rwa [eq] at h

theorem shape (x : R.Var) : P x = lift M.base ∨ ∃ p, P x = hole p := by
  obtain ⟨θ,e⟩ := base_witness ok
  exact M.shape _ θ (e x).symm

theorem test_witness (i : Bit R) :
    ∃ θ, ∀ x, R.U x → (P x).eval θ = M.pin (bit R i x) := by
  obtain ⟨g,⟨θ,e⟩,ρ,h⟩ := ok _ (test_mem M R i)
  refine ⟨θ,fun x hx => ?_⟩
  rw [← e,h,test_input M R i x hx,eval_lift]

theorem bare (x : R.Var) (hx : R.U x) : ∃ p, P x = hole p := by
  rcases shape ok x with eq | free
  · obtain ⟨i,h⟩ := nonzero R x hx
    obtain ⟨θ,e⟩ := test_witness ok i
    have matchPin := e x hx
    rw [eq,eval_lift,h] at matchPin
    exact (M.distinct matchPin).elim
  · exact free

theorem unique (x y : R.Var) (hx : R.U x) (hy : R.U y) (eq : P x = P y) : x = y := by
  apply separate R x y hx hy
  intro i
  obtain ⟨θ,e⟩ := test_witness ok i
  apply M.injective
  rw [← e x hx,← e y hy,eq]

/-- All inputs precede all outputs, so at an input only earlier
    input parameters can violate freshness. -/
theorem fresh : Fresh R.U P := by
  intro x hx
  obtain ⟨p,eq⟩ := bare ok x hx
  refine ⟨p,eq,fun y lt hit => ?_⟩
  have hy : R.U y := Nat.lt_trans lt hx
  obtain ⟨q,e⟩ := bare ok y hy
  rw [e] at hit
  have same : p = q := hit
  exact (Fin.ne_of_lt lt) (unique ok y x hy hx (by rw [eq,e,same]))

end JCA.BitPins
