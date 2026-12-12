import JCA.BitPins.Reduction

namespace JCA.BitPins
open Pattern LinearExamples
open Partition (Instance names mem_names)
variable {S : Type} {rank : S → Nat} (M : Markers rank) {R : Instance}
    (t : R.Token) (i : Bit R)

/-- With a single bit example, all inputs with a one can share one
    parameter. Copy it into one premise equality, with the base on
    the other side. The active row forces it back to the base. -/
def shared (x : R.Var) : Pattern rank Unit :=
  if x.val < R.inputs.length then
    if bit R i x then hole () else lift M.base
  else if x = R.y t.row 0 then hole () else lift M.base

theorem shared_eval (x : R.Var) :
    (shared M t i x).eval (fun _ => M.base) = M.base := by
  unfold shared
  split <;> split <;> simp [eval]

theorem shared_row :
    Ordinary (R.D rank) (R.C rank) (inst (shared M t i)) := by
  intro _
  refine ⟨⟨fun _ => M.base,⟨fun _ => M.base,fun x => (shared_eval M t i x).symm⟩,
    (premise_iff R _).mpr fun _ => rfl⟩,?_⟩
  rintro g ⟨ρ,e⟩ active
  have h := (premise_iff R _).mp active t
  have diff : R.y t.row t.pos.succ ≠ R.y t.row 0 := by
    intro eq
    have same := R.output_inj eq
    cases same
  have out (p : Fin (R.weight t.row+1)) : ¬(R.y t.row p).val < R.inputs.length := R.existential _
  rw [e,e,shared,if_neg (out _),if_pos rfl,shared,if_neg (out _),if_neg diff,eval_lift] at h
  have base : ρ = fun _ => M.base := by funext u; cases u; exact h
  have all (x : R.Var) : g x = M.base := by rw [e,base,shared_eval]
  exact (conclusion_iff R _).mpr fun _ => (all _).trans (all _).symm

theorem shared_test :
    ∃ g, inst (shared M t i) g ∧ inst (test M R i) g := by
  let ρ := fun _ : Unit => M.pin true
  let g := fun x => (shared M t i x).eval ρ
  refine ⟨g,⟨ρ,fun _ => rfl⟩,g,fun x => ?_⟩
  by_cases h : R.U x
  · rw [test_input M R i x h,eval_lift]
    unfold g
    rw [shared,if_pos (show x.val < R.inputs.length from h)]
    cases bit R i x <;> simp [ρ,eval,Markers.pin]
  · rw [test_output M R i x h]; rfl

include t in
theorem one_bit : Plain (R.D rank) (R.C rank) [complete M R,test M R i] := by
  let P := shared M t i
  refine ⟨_,graph (names R.width) P,?_⟩
  rw [(graph_presents mem_names P).eq]
  refine ⟨shared_row M t i,?_⟩
  intro e mem
  rcases List.mem_cons.mp mem with rfl | here
  · exact ⟨fun _ => M.base,⟨fun _ => M.base,fun x => (shared_eval M t i x).symm⟩,
      ⟨fun _ => M.base,fun x => (eval_lift _ _).symm⟩⟩
  · rw [List.mem_singleton.mp here]
    exact shared_test M t i

end JCA.BitPins
