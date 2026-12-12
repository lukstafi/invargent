import JCA.Programs.Blank
import JCA.Branching.Pack

namespace JCA.Programs.Fixed
open Binary Binary.Signature Binary.Problem Pattern Branching

variable {G H I : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq I] (E : R.Index) (l : I → Source L H)

def row (R : Problem L H) (l : I → Source L H) (i : Bool) (j : I) :
    JCA.Eqn arity R.Var :=
  ⟨hole (.inl (.inr (j,true))), (U R l i (.inr (j,true))).sub (fun y => hole (.inl (copy y)))⟩

def conclusion (i : Bool) := merge (E.goals.items.map (row R l i))

omit [DecidableEq I] in
theorem unbundle (es : Constraint arity R.Var) (g : R.Var → T) :
    Holds [merge es] g ↔ Holds es g := by
  simpa only [id_translate,packed] using Frames.unpack_terms (id_keeps arity) es g

theorem on_conclusion (i : Bool) (g : R.Var → T) :
    Holds [conclusion E l i] g ↔ Holds (C E l i) g := by
  have h := use E l (identityFrames arity) (id_keeps _) i g
  simp only [id_translate,id_term] at h
  rw [h,conclusion,unbundle]
  constructor
  · intro post
    refine ⟨fun y => g (.inl (copy y)),?_⟩
    funext y
    rcases y with x | ⟨j,_|_⟩
    · rfl
    · rfl
    · have eq := post _ (List.mem_map.mpr ⟨j,E.goals.complete j,rfl⟩)
      simpa only [row,eval_sub,eval] using eq.symm
  · rintro ⟨c,e⟩ _ mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    have same (x : H ⊕ I) : g (.inl (copy x)) = c x := by
      rw [← congrFun e (copy x)]
      cases x <;> rfl
    simp only [row,eval_sub,eval,funext same]
    exact (congrFun e (.inr (j,true))).symm

theorem same_premise (v : I → Source L H) (i : Bool) (g : R.Var → T) :
    Holds (D E v i) g ↔ Holds (D E l i) g := by
  simpa only [id_translate] using
    (guard E v _ (id_keeps arity) i g).trans (guard E l _ (id_keeps arity) i g).symm

theorem folded (v : I → Source L H) :
    HasAnswer (D E v) (fun i => [conclusion E l i]) ↔ HasAnswer (D E l) (C E l) := by
  simp only [HasAnswer,Answers,on_conclusion,same_premise E l v]

end JCA.Programs.Fixed
