import JCA.Programs.Install

namespace JCA.Programs
open Pattern Program

variable {S X H B : Type} {r : S → Nat} {P : Program r X} {D C : Bool → Constraint r X}

namespace Program
variable (P)

/-- A tape realizing any proposed instance of Kᵢ. The unchosen arm
    can take arbitrary field types. -/
noncomputable def tape (i : Bool) (g : P.Indices) (b : P.β i → P.Ty) (j : P.Id) : P.Ty :=
  match P.name j with
  | .alpha _ x => g x
  | .beta k y => if h : k = i then b (h ▸ y) else P.R
  | _ => P.R

@[simp] theorem tape_alpha (i : Bool) (g : P.Indices) (b : P.β i → P.Ty) (x : X) :
    P.tape i g b (P.pos (.alpha i x)) = g x := by simp [tape]

@[simp] theorem tape_beta (i : Bool) (g : P.Indices) (b : P.β i → P.Ty) (y : P.β i) :
    P.tape i g b (P.pos (.beta i y)) = b y := by simp [tape]

/-- The observable pair is the domain and codomain of the function. -/
def Pair (F : Constraint P.rank (P.Id ⊕ B)) (t u : P.Ty) :=
  ∃ v, projects F v ∧ v (P.pos .arg) = t ∧ v (P.pos .ret) = u

def Arg (F : Constraint P.rank (P.Id ⊕ B)) (t : P.Ty) := ∃ u, P.Pair F t u
end Program

namespace Compiles

variable (A : Compiles P D C) (Q : X → P.Term H)

theorem pair_iff (t : P.Term H) (s u : P.Ty) :
    P.Pair (A.install Q t) s u ↔
      ∃ θ, s = P.T (fun x => (Q x).eval θ) ∧ u = t.eval θ := by
  constructor
  · rintro ⟨v,h,arg,ret⟩
    obtain ⟨θ,z,rfl⟩ := (A.projects_iff Q t v).mp h
    simp only [A.play_pos,action] at arg ret
    exact ⟨θ,arg.symm,ret.symm⟩
  · rintro ⟨θ,rfl,rfl⟩
    let z := fun _ : P.Id => P.R
    exact ⟨_,(A.projects_iff Q t _).mpr ⟨θ,z,rfl⟩,
      A.play_pos _ _ _ _,A.play_pos _ _ _ _⟩

theorem fixed_pair (s u : P.Ty) :
    P.Pair (A.install Q P.result) s u ↔ (∃ g, inst Q g ∧ s = P.T g) ∧ u = P.R := by
  rw [A.pair_iff]
  constructor
  · rintro ⟨θ,rfl,rfl⟩
    exact ⟨⟨_,⟨θ,fun _ => rfl⟩,rfl⟩,by simp⟩
  · rintro ⟨⟨g,⟨θ,eq⟩,rfl⟩,rfl⟩
    exact ⟨θ,congrArg _ (funext eq),by simp⟩

theorem accepted_with (t : P.Term H) (ok : Answers (P.embed D) (P.embed C) (inst Q))
    (ret : ∀ θ i, Holds (P.embed D i) (fun x => (Q x).eval θ) → t.eval θ = P.R) :
    P.Solution (A.install Q t) := by
  apply (P.solution_iff _).mpr
  refine ⟨A.valid Q t,?_⟩
  rintro (i|i)
  · constructor
    · exact ⟨_,(A.projects_iff Q t _).mpr ⟨fun _ => P.R,fun _ => P.R,rfl⟩,P.fit_true _ _⟩
    · intro v h _
      obtain ⟨θ,z,rfl⟩ := (A.projects_iff _ _ _).mp h
      simp [Fits,action]
  · constructor
    · obtain ⟨g,⟨θ,instQ⟩,pre⟩ := (ok i).1
      obtain ⟨b,eq⟩ := (A.guard i g).mp pre
      refine ⟨_,(A.projects_iff Q t _).mpr ⟨θ,P.tape i g b,rfl⟩,?_⟩
      simp [Opens,action,eq,funext instQ]
    · intro v h hv
      obtain ⟨θ,z,rfl⟩ := (A.projects_iff _ _ _).mp h
      rw [opens_iff] at hv
      simp only [Opens,play_pos,action,T_inj] at hv
      let b := fun y => z (P.pos (.beta i y))
      have eq : P.introIndices i b = fun x => (Q x).eval θ := hv.2.symm.trans hv.1
      have pre := (A.guard i _).mpr ⟨b,eq⟩
      have good := (ok i).2 _ ⟨θ,fun _ => rfl⟩ pre
      rw [← eq] at good
      rw [applies_iff]
      simp only [Applies,play_pos,action]
      exact ⟨A.instantiate _ b good,ret θ i pre⟩

theorem accepted (ok : Answers (P.embed D) (P.embed C) (inst Q)) :
    P.Solution (A.install Q P.result) :=
  A.accepted_with Q P.result ok (fun _ _ _ => by simp)

end Compiles
end JCA.Programs
