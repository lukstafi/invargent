import JCA.BitPins.Forward

namespace JCA.BitPins
open Pattern
open Partition (Instance mem_names)

variable {S H : Type} {rank : S → Nat} {M : Markers rank} {R : Instance}
    {P : R.Var → Pattern rank H} {k : Nat} {V : Paint rank R k}
    (ok : LinearExamples.Covers (probes M R V) (inst P))
include ok

theorem base_witness : inst P (fun _ => M.base) := by
  obtain ⟨g,h,ρ,e⟩ := ok _ (.head _)
  have eq : g = fun _ => M.base := funext fun x => (e x).trans (eval_lift _ _)
  rwa [eq] at h

theorem shape (x : R.Var) : P x = lift M.base ∨ ∃ p, P x = hole p := by
  obtain ⟨θ,e⟩ := base_witness ok
  exact M.shape _ θ (e x).symm

theorem probe_witness (i : Fin k) :
    ∃ θ, ∀ x, R.U x → (P x).eval θ = V i x := by
  obtain ⟨g,⟨θ,e⟩,ρ,h⟩ := ok (probe R (V i)) (.tail _ (List.mem_map.mpr ⟨i,mem_names _,rfl⟩))
  refine ⟨θ,fun x hx => ?_⟩
  rw [← e,h,probe,if_pos (show x.val < R.inputs.length from hx),eval_lift]

variable (sep : Separates M R V)
include sep

theorem bare (x : R.Var) (hx : R.U x) : ∃ p, P x = hole p := by
  rcases shape ok x with eq | free
  · obtain ⟨i,h⟩ := sep.active x hx
    obtain ⟨θ,e⟩ := probe_witness ok i
    have matchPin := e x hx
    rw [eq,eval_lift] at matchPin
    exact (h matchPin.symm).elim
  · exact free

omit sep in
theorem unique (diff : Distinguishes R V) (x y : R.Var) (hx : R.U x) (hy : R.U y) (eq : P x = P y) : x = y := by
  apply diff x y hx hy
  intro i
  obtain ⟨θ,e⟩ := probe_witness ok i
  rw [← e x hx,← e y hy,eq]

/-- All inputs precede all outputs, so at an input only earlier
    input parameters can violate freshness. -/
theorem fresh : Fresh R.U P := by
  intro x hx
  obtain ⟨p,eq⟩ := bare ok sep x hx
  refine ⟨p,eq,fun y lt hit => ?_⟩
  have hy : R.U y := Nat.lt_trans lt hx
  obtain ⟨q,e⟩ := bare ok sep y hy
  rw [e] at hit
  have same : p = q := hit
  exact (Fin.ne_of_lt lt) (unique ok sep.distinct y x hy hx (by rw [eq,e,same]))

omit ok in
theorem sufficient : Forces M R V := fun _ _ h => fresh h sep

end JCA.BitPins
