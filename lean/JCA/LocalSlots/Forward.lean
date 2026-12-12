import JCA.LocalSlots.Validation

namespace JCA.LocalSlots.Packet
open Programs Pattern Branching

variable {S T X H B : Type} {r : S → Nat} {k : T → Nat}

variable (xs : Packet r) (i : Bool)

def entailment (σ : Slot xs → Pattern (wire r) (Name xs)) :
    Constraint (wire r) (Name xs) :=
  List.ofFn fun j => ⟨answer xs j,(post xs i j).sub σ⟩

theorem plan (ok : Pass xs i) :
    ∃ σ, ∀ η, Holds (joint xs i) η → Holds (entailment xs i σ) η := by
  classical
  have check := (checkRow_iff xs i).mpr ok
  unfold checkRow at check
  cases run : Decision.unify (joint xs i) with
  | none =>
    rw [run] at check
    contradiction
  | some μ =>
    rw [run] at check
    have m := Decision.unify_mgu run
    obtain ⟨σ,e⟩ := (Maximal.match_iff (alphabet r) _ _).mp
      ((Maximal.covers_iff (alphabet r) base _ _).mp check)
    refine ⟨σ,fun η sat _ mem => ?_⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    rw [e,output,eval_sub,m.ground sat]

variable (F : Frames (wire r) k)

theorem joint_target (η : Name xs → Tree k) :
    Holds (F.translate (joint xs i)) η ↔
      ∀ j, (F.term (xs.get j).2).eval (fun z => η (.inl z)) =
        (F.term (before i (xs.get j))).eval (fun z => η (.inr (j,z))) := by
  simp [Holds,joint,List.mem_ofFn,answer,pre,Frames.translate,Frames.eqn,← Frames.sub_term,
    eval_sub,eval,Frames.term]

theorem goal_target (η : Name xs → Tree k) (σ : Slot xs → Pattern (wire r) (Name xs)) :
    Holds (F.translate (entailment xs i σ)) η ↔
      ∀ j, (F.term (xs.get j).2).eval (fun z => η (.inl z)) =
        (F.term (after i (xs.get j))).eval (fun z => (F.term (σ (j,z))).eval η) := by
  simp [Holds,entailment,List.mem_ofFn,answer,post,Frames.translate,Frames.eqn,
    ← Frames.sub_term,eval_sub,eval,Frames.term]

/-- A checked packet works under every non-erasing interpretation of
    the wire alphabet. This includes loading into any program. -/
theorem forward (keep : F.Keeps) (ok : Valid xs) : Interprets F xs := by
  intro i
  obtain ⟨θ,e⟩ := (ok i).1
  constructor
  · refine ⟨fun z => F.tree (θ z),fun x m => ?_⟩
    obtain ⟨ρ,h⟩ := e x m
    refine ⟨fun z => F.tree (ρ z),?_⟩
    rw [Frames.eval_term,Frames.eval_term,h]
  · intro ζ h x m
    obtain ⟨_,sat⟩ := extend xs i θ e
    obtain ⟨σ,imp⟩ := plan xs i (ok i)
    have row j := h (xs.get j) (xs.get_mem j)
    let η : Name xs → Tree k := Sum.elim ζ (fun y => (row y.1).choose y.2)
    have pre := (joint_target xs i F η).mpr (fun j => (row j).choose_spec)
    have out := (goal_target xs i F η σ).mp (F.entail (alphabet r) keep sat imp _ pre)
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp m
    exact ⟨_,out j⟩

end JCA.LocalSlots.Packet
