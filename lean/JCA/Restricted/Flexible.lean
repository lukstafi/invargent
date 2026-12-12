import JCA.Restricted.Spare

namespace JCA.Restricted.Spare
open Binary Binary.Problem Binary.Signature Pattern

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H} {d : Option H → Raw}
  (C : (add R).Certificate d)

abbrev atSpare (R : Problem L H) : (add R).Var := .inl (.inl none)

/-- Leave the spare coordinate a parameter, even in a canonical answer. -/
def flexible : (add R).Var → Term (Option (add R).Slot)
  | .inl (.inl none) => hole none
  | v => (embed (C.tuple.flat v)).sub fun s => hole (some s)

theorem flex_eval (t : T) (θ : (add R).Slot → T) (v : (add R).Var) :
    (flexible C v).eval (fun y => y.elim t θ) =
    (embed ((adjust C t).tuple.flat v)).eval θ := by
  rcases v with (((_|h)|p)|s)
  · change t = (embed (constTree (back t))).eval θ
    have eq := evaluate (constTree (X := (add R).Slot) (back t)) (fun x => back (θ x))
    simpa only [ground_back,sub_constTree,const_raw] using eq.symm
  · rw [flexible,eval_sub]; rfl; simp
  · rw [flexible,eval_sub]; rfl; simp
  · rfl

theorem flex_inst (g : (add R).Var → T) :
    inst (flexible C) g ↔ ∃ t, inst (fun v => embed ((adjust C t).tuple.flat v)) g := by
  constructor
  · rintro ⟨ρ,h⟩
    refine ⟨ρ none,fun s => ρ (some s),fun v => ?_⟩
    rw [h,← flex_eval]
    congr 1; funext z; cases z <;> rfl
  · rintro ⟨t,θ,h⟩
    exact ⟨fun y => y.elim t θ,fun v => by rw [flex_eval,h]⟩

variable [DecidableEq I] (E : (add R).Index)

theorem answers : Answers E.D E.C (inst (flexible C)) := by
  have ok (t : T) := (pattern_iff E.reduce_single
    ((adjust C t).tuple.single_iff.mpr (adjust C t).single_tuple)).mp
    ((packed_iff (E.equations E.plan) _).mpr
      ((E.answer_iff E.plan _).mpr ((adjust C t).answer E.plan)))
  intro i
  constructor
  · obtain ⟨g,h,pre⟩ := (ok atom i).1
    exact ⟨g,(flex_inst _ _).mpr ⟨atom,h⟩,pre⟩
  · intro g h pre
    obtain ⟨t,m⟩ := (flex_inst _ _).mp h
    exact (ok t i).2 _ m pre

end JCA.Restricted.Spare
