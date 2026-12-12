import JCA.BitPins.Force

namespace JCA.BitPins
open Pattern
open Partition (Instance)
variable {S : Type} {rank : S → Nat} {k : Nat} {M : Markers rank} {R : Instance}
    {V : Paint rank R k}

/-- Give a parameter to each profile except the all-base profile.
    This assignment covers every example. It need not satisfy the row. -/
theorem necessary (force : Forces M R V) : Separates M R V := by
  classical
  let H := Fin k → Tree rank
  let low : H := fun _ => M.base
  let profile : R.Var → H := fun x i => V i x
  let bind : H → Pattern rank H := fun p => if p = low then lift M.base else hole p
  let P := bind ∘ profile
  have coverage : LinearExamples.Covers (probes M R V) (inst P) := by
    intro e mem
    rcases cases_probe M R V e mem with rfl | ⟨i,rfl⟩
    · refine ⟨fun _ => M.base,⟨fun _ => M.base,fun x => ?_⟩,
        ⟨fun _ => M.base,fun _ => (eval_lift _ _).symm⟩⟩
      rw [show P x = bind (profile x) from rfl]
      unfold bind
      split
      · exact (eval_lift _ _).symm
      · rfl
    · let g := fun x => V i x
      refine ⟨g,⟨fun p => p i,fun x => ?_⟩,g,fun x => ?_⟩
      · change profile x i = (bind (profile x)).eval _
        unfold bind
        split
        · rename_i h
          rw [eval_lift,h]
        · rfl
      · rw [probe]
        split
        · exact (eval_lift _ _).symm
        · rfl
  have free := force H P coverage
  have diff (x y : R.Var) (hx : R.U x) (lt : y < x) : P x ≠ P y := by
    obtain ⟨p,eq,fresh⟩ := free x hx
    intro same
    apply fresh y lt
    rw [←same,eq]
    exact rfl
  constructor
  · intro x hx
    obtain ⟨p,eq,_⟩ := free x hx
    apply Classical.byContradiction
    intro neg
    have h : profile x = low := funext fun i => Classical.byContradiction fun ne => neg ⟨i,ne⟩
    have ground : P x = lift M.base := if_pos h
    exact no_lift M.base p (by rw [←ground,eq]; exact rfl)
  · intro x y hx hy same
    have eq : P x = P y := congrArg bind (funext same)
    apply Fin.ext
    apply Classical.byContradiction
    intro ne
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact diff y x hy lt eq.symm
    · exact diff x y hx gt eq

/-- Exact criterion for forcing the input parameters from examples
    alone. The implication row does not enter this criterion. -/
theorem force_iff : Forces M R V ↔ Separates M R V := ⟨necessary,sufficient⟩

end JCA.BitPins
