import JCA.BitPins.Samples

namespace JCA.BitPins
open Pattern LinearExamples
open Partition (Instance names names_nd)
variable {S X : Type} {rank : S → Nat} (M : Markers rank) (R : Instance)

private theorem ground (t : Tree rank) : (lift t : Pattern rank X).vars = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  exact fun x h => no_lift t x ((mem_vars _ x).mp h)

theorem complete_blanks (xs : List R.Var) :
    (xs.flatMap fun x => (complete M R x).vars) = [] := by
  simp [complete,ground]

/-- The entire list of blank occurrences is exactly the corresponding
    sublist of output coordinates. There are no blanks inside terms. -/
theorem probe_blanks (v : R.Var → Tree rank) (xs : List R.Var) :
    (xs.flatMap fun x => (probe R v x).vars) =
      xs.filter (fun x => decide (R.inputs.length ≤ x.val)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.val < R.inputs.length
    · rw [List.flatMap_cons,ih,probe, if_pos h,ground,List.nil_append]
      exact (List.filter_cons_of_neg (by simp [Nat.not_le_of_lt (show x.val < _ from h)])).symm
    · rw [List.flatMap_cons,ih,probe, if_neg h]
      exact (List.filter_cons_of_pos (by simp [Nat.le_of_not_gt (show ¬x.val < _ from h)])).symm

theorem probes_independent {k : Nat} (V : Paint rank R k) :
    Independent (names R.width) (probes M R V) := by
  intro e mem
  unfold Restricted.Linear
  rcases cases_probe M R V e mem with rfl | ⟨i,rfl⟩
  · rw [complete_blanks]
    exact List.nodup_nil
  · rw [probe_blanks]
    exact List.Pairwise.filter _ (names_nd _)

theorem independent : Independent (names R.width) (samples M R) :=
  probes_independent M R (bits M R)

theorem partial_ground (e : Example rank R) (mem : e ∈ samples M R) (x : R.Var) :
    e x = hole x ∨ ∃ bit, e x = lift (M.pin bit) := by
  rcases cases_sample M R e mem with rfl | ⟨i,rfl⟩
  · exact .inr ⟨false,rfl⟩
  · by_cases h : R.U x
    · exact .inr ⟨_,test_input M R i x h⟩
    · exact .inl (test_output M R i x h)

theorem pins_only (e : Example rank R) (mem : e ∈ samples M R) (x : R.Var) (hx : R.U x) :
    ∃ bit, e x = lift (M.pin bit) := by
  rcases cases_sample M R e mem with rfl | ⟨i,rfl⟩
  · exact ⟨false,rfl⟩
  · exact ⟨_,test_input M R i x hx⟩

end JCA.BitPins
