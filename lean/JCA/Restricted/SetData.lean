import JCA.Restricted.Recheck

namespace JCA.Restricted.Spare
open Binary Binary.Problem Binary.Signature Pattern Branching

variable {G I H S : Type} {L : Layout (G ⊕ I)} {R : Problem L H} {r : S → Nat}
  [DecidableEq I] (P : Padding r) (E : (add R).Index)

/-- The old reduction can prescribe the spare coordinate arbitrarily,
    even to a type mentioning new symbols of the larger signature. -/
theorem setData (binary : r P.f = 2) (t : Tree r) {env : Option H → Ground L}
    (sol : (add R).Solves env) :
    ∃ (X : Type) (Q : (add R).Var → Pattern r X),
      Answers (P.rows E.D) (P.rows E.C) (inst Q) ∧ Q (atSpare R) = lift t := by
  let C := sol.certificate
  let Q := fun v => P.pad.term (flexible C v)
  have good : Answers (P.rows E.D) (P.rows E.C) (inst Q) :=
    P.pad.patterns source P.pad_keeps (answers C E)
  have ok : P.Compatible E Q := by
    intro i
    obtain ⟨_,⟨ρ,e⟩,pre⟩ := (good i).1
    exact ⟨ρ,by rwa [funext e] at pre⟩
  let fill : Option (add R).Slot → Pattern r (add R).Slot := fun y => y.elim (lift t) hole
  refine ⟨_,fun v => (Q v).sub fill,?_,rfl⟩
  intro i
  constructor
  · obtain ⟨ρ,sat,fixed⟩ := recheck binary ok (fun _ => t) i
    have same : (fun y => (fill y).eval (fun s => ρ (some s))) = ρ := by
      funext y
      cases y
      · exact (eval_lift _ _).trans (fixed none).symm
      · rfl
    refine ⟨_,⟨fun s => ρ (some s),fun v => ?_⟩,sat⟩
    rw [eval_sub,same]
  · rintro g ⟨ρ,e⟩ pre
    exact (good i).2 g ⟨fun y => (fill y).eval ρ,fun v => by rw [e,eval_sub]⟩ pre

end JCA.Restricted.Spare
