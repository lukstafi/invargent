import JCA.Restricted.Play

namespace JCA.Restricted
open Programs Pattern

variable {S X H : Type} {r : S → Nat} (P : Program r X)

namespace Plan
open Program
noncomputable section

variable (Q : X → P.Term H) (t : P.Term H) (a : Plan P H)

theorem accepted (ok : Accept P Q) (good : Calls P Q a)
    (ret : ∀ θ i b, (fun x => (Q x).eval θ) = P.introIndices i b → t.eval θ = P.R) :
    P.Solution (install P Q t a) := by
  apply (P.solution_iff _).mpr
  refine ⟨valid _ _ _ _,?_⟩
  rintro (i|i)
  · constructor
    · exact ⟨_,(projects_iff P Q t a _).mpr ⟨fun _ => P.R,fun _ => P.R,rfl⟩,P.fit_true _ _⟩
    · intro v h _
      obtain ⟨θ,u,rfl⟩ := (projects_iff _ _ _ _ _).mp h
      simp [Fits,play,write,eval_sub,eval]
  · constructor
    · obtain ⟨g,⟨θ,h⟩,b,e⟩ := (ok i).1
      have eq : (fun x => (Q x).eval θ) = P.introIndices i b := (funext h).symm.trans (funext e)
      refine ⟨_,(projects_iff P Q t a _).mpr ⟨θ,P.tape i g b,rfl⟩,?_⟩
      simp [Opens,play,write,eval_sub,eval,funext h,eq]
    · intro v h hv
      obtain ⟨θ,u,rfl⟩ := (projects_iff _ _ _ _ _).mp h
      simp only [opens_iff,Opens,play,name_pos,write,tag_eval,eval_sub,eval,
        Sum.elim_inl,Sum.elim_inr,T_inj] at hv
      let b := fun y => u (P.pos (.beta i y))
      have eq : (fun x => (Q x).eval θ) = P.introIndices i b := hv.1.symm.trans hv.2
      simp only [applies_iff,Applies,play,name_pos,write,eval_sub,eval,Sum.elim_inl,Sum.elim_inr]
      refine ⟨?_,ret θ i b eq⟩
      have same : (fun v => (source P i v).eval (Sum.elim u θ)) = Sum.elim θ b := by
        funext v
        cases v <;> rfl
      rw [same]
      exact good _ _ _ eq

end
end Plan

namespace Equivalence
open Program
variable {P} {B : Type} {F : Constraint P.rank (P.Id ⊕ B)}

theorem opening (ok : P.Solution F) (i : Bool) (b : P.β i → P.Ty) {t : P.Ty}
    (pair : P.Pair F (P.T (P.introIndices i b)) t) :
    inst (use P i) b ∧ t = P.R := by
  let g := P.introIndices i b
  obtain ⟨v,h,arg,ret,all⟩ := arbitrary_opening ok pair (P.tape i g b)
  have alpha (x) : v (P.pos (.alpha i x)) = g x :=
    (all _ ((P.univ_pos (.alpha i x)).mpr trivial)).trans (P.tape_alpha i g b x)
  have beta (y) : v (P.pos (.beta i y)) = b y :=
    (all _ ((P.univ_pos (.beta i y)).mpr trivial)).trans (P.tape_beta i g b y)
  have can : P.Opens i v := by
    rw [Opens,funext alpha,funext beta]
    exact ⟨arg.symm,rfl⟩
  have case := ((P.solution_iff _).mp ok).2 (.body i)
  have applies := (P.applies_iff i v).mp (case.2 v h ((P.opens_iff i v).mpr can))
  exact ⟨⟨_,congrFun (applies.1.trans (funext beta)).symm⟩,ret.symm.trans applies.2⟩

variable (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant)

theorem extract_live (ok : P.Solution F) {q : P.Id → P.Term H} (pres : Presents F q) :
    Core.LiveType P syms Γ inv (P.tag (P.extract q)) (q (P.pos .ret)) := by
  rw [typed]
  constructor
  · intro i
    constructor
    · obtain ⟨v,h,⟨matched,indices⟩,_⟩ := P.live ok i
      obtain ⟨g,w,e⟩ := argument ok pres h
      have eq := P.T_inj.mp (matched.trans e)
      exact ⟨g,w,_,congrFun (eq.symm.trans indices)⟩
    · rintro _ h b rfl
      obtain ⟨_,pair⟩ := (range ok pres _).mpr ⟨_,h,rfl⟩
      exact (opening ok i b pair).1
  · intro θ i b e
    have pair := (range_pair ok pres _ _).mpr ⟨θ,congrArg P.T e.symm,rfl⟩
    exact (opening ok i b pair).2

/-- The two interpretations agree on the entire pair relation for
    arbitrary K and U. This includes instances opening neither case. -/
theorem correspondence (P : Program r X) (pairs : P.Ty → P.Ty → Prop) :
    (∃ (B : Type) (F : Constraint P.rank (P.Id ⊕ B)), P.Solution F ∧
      ∀ s t, pairs s t ↔ P.Pair F s t) ↔
    (∃ (H : Type) (p q : P.Term H), Core.LiveType P syms Γ inv p q ∧
      ∀ s t, pairs s t ↔ ∃ θ, s = p.eval θ ∧ t = q.eval θ) := by
  constructor
  · rintro ⟨B,F,ok,eq⟩
    obtain ⟨Q,pres,_⟩ := realize ok
    refine ⟨_,_,_,extract_live syms Γ inv ok pres,?_⟩
    intro s t
    simpa only [tag_eval] using (eq s t).trans (range_pair ok pres s t)
  · rintro ⟨H,p,t,h,eq⟩
    obtain ⟨Q,rfl⟩ := Core.domain _ _ h
    obtain ⟨ok,ret⟩ := (typed P syms Γ inv Q t).mp h
    obtain ⟨a,call⟩ := plan P Q ok
    exact ⟨_,_,Plan.accepted P Q t a ok call ret,
      fun s u => (eq s u).trans (Plan.pair_iff P Q t a s u).symm⟩

theorem raw (P : Program r X) :
    HasPrefixAnswer P.univ P.premise P.conclusion ↔ Core.Inhabits P syms Γ inv := by
  rw [← P.typable_iff,← exists_iff]
  constructor
  · rintro ⟨B,F,ok⟩
    obtain ⟨q,pres,_⟩ := realize ok
    exact ⟨_,_,((typed _ _ _ _ _ _).mp (extract_live syms Γ inv ok pres)).1⟩
  · rintro ⟨H,Q,ok⟩
    obtain ⟨a,call⟩ := plan P Q ok
    exact ⟨_,_,Plan.accepted P Q P.result a ok call (by simp)⟩

end Equivalence
end JCA.Restricted
