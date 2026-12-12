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

theorem pair_iff (t u : P.Ty) :
    P.Pair (A.install Q) t u ↔ (∃ g, inst Q g ∧ t = P.T g) ∧ u = P.R := by
  constructor
  · rintro ⟨v,h,arg,ret⟩
    obtain ⟨g,z,instQ,rfl⟩ := (A.projects_iff Q v).mp h
    simp only [A.play_pos,action] at arg ret
    exact ⟨⟨g,instQ,arg.symm⟩,ret.symm⟩
  · rintro ⟨⟨g,q,rfl⟩,rfl⟩
    let z := fun _ : P.Id => P.R
    exact ⟨A.play g z,(A.projects_iff Q _).mpr ⟨g,z,q,rfl⟩,
      A.play_pos _ _ _,A.play_pos _ _ _⟩

theorem accepted (ok : Answers (P.embed D) (P.embed C) (inst Q)) :
    P.Solution (A.install Q) := by
  apply (P.solution_iff _).mpr
  refine ⟨A.valid Q,?_⟩
  rintro (i|i)
  · constructor
    · let g := fun x => (Q x).eval (fun _ => P.R)
      have q : inst Q g := ⟨_,fun _ => rfl⟩
      exact ⟨A.play g (fun _ => P.R),(A.projects_iff Q _).mpr ⟨_,_,q,rfl⟩,P.fit_true _ _⟩
    · intro v h _
      obtain ⟨g,z,_,rfl⟩ := (A.projects_iff _ _).mp h
      simp [Fits,action]
  · constructor
    · obtain ⟨g,instQ,pre⟩ := (ok i).1
      obtain ⟨b,eq⟩ := (A.guard i g).mp pre
      let u := P.tape i g b
      refine ⟨A.play g u,(A.projects_iff _ _).mpr ⟨g,u,instQ,rfl⟩,?_⟩
      simp [Opens,action,u,eq]
    · intro v h hv
      obtain ⟨g,z,q,rfl⟩ := (A.projects_iff _ _).mp h
      rw [opens_iff] at hv
      simp only [Opens,play_pos,action,T_inj] at hv
      let b := fun y => z (P.pos (.beta i y))
      have eq : P.introIndices i b = g := hv.2.symm.trans hv.1
      have good : Holds (P.embed C i) g := (ok i).2 g q ((A.guard i _).mpr ⟨b,eq⟩)
      rw [← eq] at good
      rw [applies_iff]
      simp only [Applies,play_pos,action]
      exact ⟨A.instantiate _ b good,trivial⟩

end Compiles
end JCA.Programs
