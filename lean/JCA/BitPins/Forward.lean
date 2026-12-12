import JCA.BitPins.Shape
import JCA.Partition.Forward

namespace JCA.BitPins
open Pattern LinearExamples
open Partition (Instance names mem_names mem_slots)
open Partition.Instance (body body_input body_output copy_exact)
variable {S H : Type} {rank : S → Nat} (M : Markers rank) (R : Instance)

theorem plain_patterns (es : Samples rank R.Var R.Var) :
    Plain (R.D rank) (R.C rank) es ↔ ∃ (H : Type) (P : R.Var → Pattern rank H),
    Ordinary (R.D rank) (R.C rank) (inst P) ∧ LinearExamples.Covers es (inst P) := by
  constructor
  · rintro ⟨K,E,row,cover⟩
    obtain ⟨v,sat,_⟩ := (row ()).1
    obtain ⟨P,h⟩ := presents_of_sat sat
    rw [h.eq] at row cover
    exact ⟨_,P,row,cover⟩
  · rintro ⟨K,P,row,cover⟩
    refine ⟨_,graph (names R.width) P,?_⟩
    rw [(graph_presents mem_names P).eq]
    exact ⟨row,cover⟩

theorem patterns : target M R ↔ ∃ (H : Type) (P : R.Var → Pattern rank H),
    Ordinary (R.D rank) (R.C rank) (inst P) ∧ LinearExamples.Covers (samples M R) (inst P) :=
  plain_patterns R _

theorem premise_iff (g : R.Var → Tree rank) :
    Holds (R.D rank) g ↔ ∀ t : R.Token, g (R.y t.row 0) = g (R.y t.row t.pos.succ) := by
  simp [Holds,Instance.D,Instance.tokens,Instance.premise,eval]

theorem conclusion_iff (g : R.Var → Tree rank) :
    Holds (R.C rank) g ↔ ∀ t : R.Step, g (R.h t.row 0) = g (R.h t.row t.pos.succ) := by
  simp [Holds,Instance.C,Instance.steps,Instance.conclusion,eval]

variable {R} {f : R.Item → R.Group} (ok : R.Balanced f)

theorem copies (x : R.Var) : ∃ h : R.Input, body rank ok x = hole (R.input h) := by
  by_cases hx : R.U x
  · obtain ⟨i,rfl⟩ := (R.prefix_shape x).1.mp hx
    exact ⟨i,body_input ok i⟩
  · obtain ⟨y,rfl⟩ := (R.prefix_shape x).2.mp hx
    exact ⟨_,body_output ok y⟩

theorem base_in : inst (body rank ok) (fun _ => M.base) := by
  refine ⟨fun _ => M.base,fun x => ?_⟩
  obtain ⟨i,e⟩ := copies (rank := rank) ok x
  rw [e]; rfl

include M in
theorem ordinary : Ordinary (R.D rank) (R.C rank) (inst (body rank ok)) := by
  intro _
  refine ⟨⟨_,base_in M ok,(premise_iff R _).mpr (fun _ => rfl)⟩,?_⟩
  rintro g ⟨ρ,e⟩
  rw [funext e]
  have eq := copy_exact ok ρ
  rw [holds_map,holds_map] at eq
  exact eq.mp

/-- For a probe choose the pinned values as the assignment of
    the input names. The output values themselves fill the blanks. -/
theorem probes_covered {k : Nat} (V : Paint rank R k) :
    LinearExamples.Covers (probes M R V) (inst (body rank ok)) := by
  intro e mem
  rcases cases_probe M R V e mem with rfl | ⟨i,rfl⟩
  · exact ⟨_,base_in M ok,⟨fun _ => M.base,fun x => (eval_lift M.base _).symm⟩⟩
  · let ρ := V i
    let g := fun x => (body rank ok x).eval ρ
    refine ⟨g,⟨ρ,fun _ => rfl⟩,g,fun x => ?_⟩
    by_cases h : R.U x
    · rw [probe,if_pos (show x.val < R.inputs.length from h),eval_lift]
      obtain ⟨j,rfl⟩ := (R.prefix_shape x).1.mp h
      unfold g
      rw [body_input]
      rfl
    · rw [probe,if_neg (show ¬ x.val < R.inputs.length from h)]; rfl

theorem forward (feasible : R.Feasible) : target M R := by
  obtain ⟨f,h⟩ := feasible
  exact (patterns M R).mpr ⟨_,_,ordinary M h,probes_covered M h (bits M R)⟩

end JCA.BitPins
