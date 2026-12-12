import JCA.LocalSlots.Wire

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S X Y H Z : Type} {r : S → Nat}

variable (P : Program r X) (M : Program r Y)

open Restricted

def Form {T : Type} {k : T → Nat} (q : X → Pattern k H)
    (K : X → Pattern k Y) (U : Y → Pattern k Z) :=
  (∃ g, inst q g ∧ inst K g) ∧
    ∀ g, inst q g → ∀ b, g = (fun x => (K x).eval b) → inst U b

variable {T : Type} {k : T → Nat} (F : Frames P.rank k)

theorem translated (q : X → P.Term H) (i : Bool) (η : H ⊕ P.β i → Tree k) :
    Holds (F.translate (joint P q i)) η ↔
      ∀ x, (F.term (q x)).eval (fun u => η (.inl u)) =
        (F.term (Restricted.intro P i x)).eval (fun y => η (.inr y)) := by
  simp only [joint,Frames.translate,Holds,List.forall_mem_map,P.xs.complete,forall_const,
    Frames.eqn,← Frames.sub_term,eval_sub]
  rfl

/-- Non-erasure preserves each step of the original unification trace,
    even at a target valuation that does not encode a source valuation. -/
theorem carry (keep : F.Keeps) {q : X → P.Term H} (ok : Accept P q) (i : Bool) :
    Form (fun x => F.term (q x)) (fun x => F.term (Restricted.intro P i x))
      (fun y => F.term (Restricted.use P i y)) := by
  obtain ⟨a,call⟩ := plan P q ok
  obtain ⟨_,⟨θ,h⟩,b,e⟩ := (ok i).1
  have sat := (joint_iff P q i (Sum.elim θ b)).mpr ((funext h).symm.trans (funext e))
  constructor
  · have openCase := (translated P F q i _).mp (F.holds sat)
    exact ⟨_,⟨_,fun _ => rfl⟩,⟨_,openCase⟩⟩
  · rintro g ⟨μ,e⟩ d rfl
    have pre := (translated P F q i (Sum.elim μ d)).mpr (fun x => (e x).symm)
    let c z := (F.term (a i z)).eval (Sum.elim μ d)
    refine ⟨c,fun y => ?_⟩
    let C : Constraint P.rank (H ⊕ P.β i) :=
      [⟨hole (.inr y),(Restricted.use P i y).sub (a i)⟩]
    have imp (η : H ⊕ P.β i → P.Ty) (s : Holds (joint P q i) η) : Holds C η := by
      have same := congrFun (call i _ _ ((joint_iff P q i η).mp s)) y
      have eq : Sum.elim (fun u => η (.inl u)) (fun v => η (.inr v)) = η := by
        funext z; cases z <;> rfl
      rw [eq] at same
      simp only [C,Holds,List.mem_singleton,forall_eq,eval,eval_sub]
      exact same.symm
    have f := F.entail P.alphabet keep sat imp _ pre
    simp only [C,Frames.translate,List.map_cons,List.map_nil,Holds,List.mem_singleton,
      forall_eq,Frames.eqn,← Frames.sub_term,eval_sub] at f
    exact f

/-- Interpret old constructors literally and serialize every other
    application as a list using the arrow. -/
theorem transport {q : X → P.Term H} (ok : Accept P q) (sep : NoCross P) :
    Local P M (fun x => (load M).term ((save P).term (q x))) := by
  simp only [← stored]
  intro i
  have h := carry P (through P M) (faithful P M) ok i
  simp only [Restricted.intro,Restricted.use,unchanged] at h
  constructor
  · obtain ⟨_,⟨θ,e⟩,b,f⟩ := h.1
    exact ⟨θ,fun x => ⟨b,(e x).symm.trans (f x)⟩⟩
  · intro μ k
    obtain ⟨d,m⟩ := (open_iff P M sep i _).mp k
    obtain ⟨c,f⟩ := h.2 _ ⟨μ,fun _ => rfl⟩ d (funext m)
    intro x
    refine ⟨c,?_⟩
    rw [after_eval,← funext f]
    exact m x

end JCA.LocalSlots
