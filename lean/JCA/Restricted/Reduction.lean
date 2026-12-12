import JCA.Restricted.Extract

namespace JCA.Restricted.Packed
open Programs Binary Binary.Signature Pattern InvarGenT

variable {X : Type} {P : Program arity X} {D C : Bool → Constraint arity X}

def extend (D : Bool → Constraint arity X) := fun i => signature.extend.translate (D i)

structure Realizes (P : Program arity X) (D C : Bool → Constraint arity X) : Prop where
  guard : ∀ i g, Holds (extend D i) g ↔ ∃ b, before P i b = g
  use : ∀ i b, Holds (extend C i) (before P i b) ↔ ∃ c, after P i c = b

theorem translation (A : Realizes P D C) (Γ : Env) (inv : Invariant) :
    Inhabits P Γ inv ↔ HasAnswer D C := by
  have back : HasAnswer (extend D) (extend C) ↔ HasAnswer D C := by
    unfold extend
    rw [signature.old_symbols]
    exact signature.padding.extension rfl D C
  rw [← back]
  constructor
  · rintro ⟨H,p,sound,live⟩
    refine ⟨_,extract P p,fun i => ⟨?_,?_⟩⟩
    · obtain ⟨θ,s,t,Δ,e,h⟩ := live i
      obtain ⟨b,rfl,_⟩ := (binds P i _ _).mp h
      exact ⟨_,(extracted _ _ _).mpr ⟨θ,t,e⟩,(A.guard _ _).mpr ⟨b,rfl⟩⟩
    · intro g sat pre
      obtain ⟨b,rfl⟩ := (A.guard _ _).mp pre
      obtain ⟨θ,t,e⟩ := (extracted _ _ _).mp sat
      have checks := sound θ
      rw [e,typed_iff] at checks
      exact (A.use _ _).mpr (checks i b rfl).2
  · intro yes
    obtain ⟨H,Q,ok⟩ := (answers_are_patterns false P.xs.complete _ _).mp yes
    refine ⟨H,Core.function signature (signature.tag (fun _ => pack P.xs Q)) signature.result,
      ?_,?_⟩
    · intro θ
      rw [Core.eval_function,Program.tag_eval,pack_eval]
      apply (typed_iff P (fun x => (Q x).eval θ) _ _ _).mpr
      intro i b e
      have h := (ok i).2 _ ⟨θ,fun _ => rfl⟩ ((A.guard _ _).mpr ⟨b,e.symm⟩)
      rw [e] at h
      exact ⟨by simp,(A.use _ _).mp h⟩
    · intro i
      obtain ⟨g,⟨θ,h⟩,pre⟩ := (ok i).1
      obtain ⟨b,rfl⟩ := (A.guard _ _).mp pre
      refine ⟨θ,_,_,_,Core.eval_function _ _ _ _,(binds P i _ _).mpr ⟨b,?_,rfl⟩⟩
      rw [Program.tag_eval,pack_eval,← funext h]
      rfl

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq I] [DecidableEq H] (E : R.Index) (l : I → Source L H)

theorem fixed : Realizes (Fixed.program E l) (Fixed.D E l) (Fixed.C E l) :=
  ⟨Fixed.guard E l _ signature.keeps,
   fun i b => Fixed.use E l _ signature.keeps i (before (Fixed.program E l) i b)⟩

variable {J F : Type} [DecidableEq J] [DecidableEq F] [DecidableEq X]
    (M : Chains.System J F X)

/-- With just unary T, E₁, E₂ and nullary R on top of a/0 and f/2,
    live typability still captures ground-hypothesis SREU. -/
theorem reduction (Γ : Env) (inv : Invariant) :
    Inhabits (Fixed.compile M) Γ inv ↔ ∃ d, M.Solves d := by
  rw [Fixed.compile,translation (fixed _ _),
    Fixed.reduction M.compile _ (Chains.atom none M.base)]
  exact (M.augment.chains none).trans (exists_congr M.augment_iff)

theorem pinned (x : X) (w : Chains.Data F) (Γ : Env) (inv : Invariant) :
    Inhabits (Fixed.Pin.matchOf M x w) Γ inv ↔ ∃ d, M.Solves d ∧ d x = w :=
  (translation (fixed _ _) Γ inv).trans (Fixed.Pin.instance_iff M x w)

end JCA.Restricted.Packed
