import JCA.Programs.Scheme

namespace JCA.Programs.Core
open InvarGenT Program Pattern

noncomputable section
variable {S X B H : Type} {r : S → Nat} {P : Program r X} {D C : Bool → Constraint r X}
    (symbols : Roster S) (A : Compiles P D C) (Γ : Env) (inv : Invariant)

include A

theorem extract_live {F : Constraint P.rank (P.Id ⊕ B)} (ok : P.Solution F)
    {Q : P.Id → P.Term H} (pres : Presents F Q) :
    LiveType P symbols Γ inv (P.tag (P.extract Q)) (Q (P.pos .ret)) := by
  rw [exact_type symbols A]
  refine ⟨A.answer ok pres,?_⟩
  intro θ i pre
  have pair := (range_pair ok pres _ _).mpr ⟨θ,rfl,rfl⟩
  exact (A.on_case ok pair i pre).2

theorem realize_live (Q : X → P.Term H) (t : P.Term H) :
    LiveType P symbols Γ inv (P.tag Q) t ↔ P.Solution (A.install Q t) := by
  rw [exact_type symbols A]
  constructor
  · exact fun ⟨ok,ret⟩ => A.accepted_with Q t ok ret
  · intro ok
    constructor
    · intro i
      constructor
      · obtain ⟨v,f,⟨matchEq,indices⟩,_⟩ := P.live ok i
        have pair : P.Pair (A.install Q t) _ _ := ⟨v,f,rfl,rfl⟩
        obtain ⟨θ,eq,_⟩ := (A.pair_iff Q t _ _).mp pair
        exact ⟨_,⟨θ,fun _ => rfl⟩,(A.guard _ _).mpr
          ⟨_,indices.symm.trans (P.T_inj.mp (matchEq.trans eq))⟩⟩
      · rintro g ⟨θ,e⟩ pre
        have pair := (A.pair_iff Q t _ _).mpr ⟨θ,congrArg P.T (funext e),rfl⟩
        exact (A.on_case ok pair i pre).1
    · intro θ i pre
      have pair := (A.pair_iff Q t _ _).mpr ⟨θ,rfl,rfl⟩
      exact (A.on_case ok pair i pre).2

/-- The two readings give the same families of *pairs* of argument
    and result types. Shared parameters keep their correlations, even
    at instances that open neither constructor. -/
theorem correspondence (pairs : P.Ty → P.Ty → Prop) :
    (∃ (B : Type) (F : Constraint P.rank (P.Id ⊕ B)), P.Solution F ∧
      ∀ s t, pairs s t ↔ P.Pair F s t) ↔
    (∃ (H : Type) (p q : P.Term H), LiveType P symbols Γ inv p q ∧
      ∀ s t, pairs s t ↔ ∃ θ, s = p.eval θ ∧ t = q.eval θ) := by
  constructor
  · rintro ⟨B,F,ok,eq⟩
    obtain ⟨Q,pres,_⟩ := realize ok
    refine ⟨_,_,_,extract_live symbols A Γ inv ok pres,?_⟩
    intro s t
    simpa only [tag_eval] using (eq s t).trans (range_pair ok pres s t)
  · rintro ⟨H,p,q,live,eq⟩
    obtain ⟨Q,rfl⟩ := domain _ _ live
    refine ⟨_,_,(realize_live symbols A Γ inv Q q).mp live,?_⟩
    intro s t
    rw [A.pair_iff]
    simpa only [tag_eval] using eq s t

end
end JCA.Programs.Core
