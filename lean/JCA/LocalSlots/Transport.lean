import JCA.LocalSlots.Wire

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S X Y H Z : Type} {r : S → Nat}

variable (P : Program r X) (M : Program r Y)

open Restricted

theorem translated (q : X → P.Term H) (i : Bool) (η : H ⊕ P.β i → M.Ty) :
    Holds ((through P M).translate (joint P q i)) η ↔
      ∀ x, ((through P M).term (q x)).eval (fun u => η (.inl u)) =
        (Before P M i x).eval (fun y => η (.inr y)) := by
  simp only [joint,Frames.translate,Holds,List.forall_mem_map,P.xs.complete,forall_const,
    Frames.eqn,← Frames.sub_term,eval_sub,Restricted.intro,unchanged,Before]
  rfl

/-- Interpret old constructors literally and serialize every other
    application as a list using the arrow. Non-erasure preserves each
    step of the original unification trace, even at a target valuation
    that does not itself encode a source valuation. -/
theorem transport {q : X → P.Term H} (ok : Accept P q) (sep : NoCross P) :
    Local P M (fun x => (load M).term ((save P).term (q x))) := by
  obtain ⟨a,call⟩ := plan P q ok
  simp only [← stored]
  intro i
  obtain ⟨_,⟨θ,h⟩,b,e⟩ := (ok i).1
  let F := through P M
  have sat := (joint_iff P q i (Sum.elim θ b)).mpr ((funext h).symm.trans (funext e))
  constructor
  · have openCase := (translated P M q i _).mp (F.holds sat)
    exact ⟨_,fun x => ⟨_,openCase x⟩⟩
  · intro μ k
    obtain ⟨d,m⟩ := (open_iff P M sep i _).mp k
    have pre := (translated P M q i (Sum.elim μ d)).mpr m
    let c z := (F.term (a i z)).eval (Sum.elim μ d)
    have use_eq (y : P.β i) : d y = (M.extend.term (P.U i y)).eval c := by
      let C : Constraint P.rank (H ⊕ P.β i) :=
        [⟨hole (.inr y),(Restricted.use P i y).sub (a i)⟩]
      have imp (η : H ⊕ P.β i → P.Ty) (s : Holds (joint P q i) η) : Holds C η := by
        have same := congrFun (call i _ _ ((joint_iff P q i η).mp s)) y
        have eq : Sum.elim (fun u => η (.inl u)) (fun v => η (.inr v)) = η := by
          funext z; cases z <;> rfl
        rw [eq] at same
        simp only [C,Holds,List.mem_singleton,forall_eq,eval,eval_sub]
        exact same.symm
      have f := F.entail P.alphabet (faithful P M) sat imp _ pre
      simp only [C,Frames.translate,List.map_cons,List.map_nil,Holds,List.mem_singleton,
        forall_eq,Frames.eqn,← Frames.sub_term,eval_sub,Restricted.use,F,unchanged] at f
      exact f
    intro x
    refine ⟨c,?_⟩
    rw [after_eval,← funext use_eq]
    exact m x

end JCA.LocalSlots
