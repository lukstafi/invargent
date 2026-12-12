import JCA.Programs.Replays

namespace JCA.Programs.Replays.Example43
open Pattern

inductive Var
  | x | y | z

def names : Roster Var := ⟨[.x,.y,.z],by intro v; cases v <;> simp,by simp⟩

def D (i : Bool) : Constraint rank Var :=
  [⟨hole .y,fork false (atom i) (hole .x)⟩]

def C (i : Bool) : Constraint rank Var := [⟨hole .z,atom i⟩]

def P : Program rank Var where
  xs := names
  β _ := Bool
  γ _ := Unit
  beta _ := Core.binary
  gamma _ := ⟨[()],by simp,by simp⟩
  K i
    | .x => hole false
    | .y => fork false (atom i) (hole false)
    | .z => hole true
  U i
    | false => hole ()
    | true => atom i

@[simp] theorem pre (i : Bool) (g : P.Indices) :
    Holds (P.embed D i) g ↔ g .y = f P false (a P i) (g .x) := by
  simp [Program.embed,D,Holds,Branching.Frames.translate,Branching.Frames.eqn]

@[simp] theorem post (i : Bool) (g : P.Indices) :
    Holds (P.embed C i) g ↔ g .z = a P i := by
  simp [Program.embed,C,Holds,Branching.Frames.translate,Branching.Frames.eqn]

theorem intro_y (i : Bool) (b : Bool → P.Ty) :
    P.introIndices i b .y = f P false (a P i) (b false) := by
  change (P.extend.term (fork false (atom i) (hole false))).eval b = _
  simp

theorem use_z (i : Bool) (c : Unit → P.Ty) :
    P.useIndices i c true = a P i := atom_eval _ _ _

def compiled : Compiles P D C where
  copy _ _ := false
  guard i g := by
    rw [pre]
    constructor
    · intro h
      let b := fun j : Bool => if j then g .z else g .x
      refine ⟨b,?_⟩
      funext v
      cases v with
      | x | z => rfl
      | y => exact (intro_y i b).trans h.symm
    · rintro ⟨b,rfl⟩
      exact intro_y i b
  use i b := by
    rw [post]
    constructor
    · intro h
      refine ⟨fun _ => b false,?_⟩
      funext v
      cases v
      · rfl
      · exact (use_z i _).trans h.symm
    · rintro ⟨c,rfl⟩
      exact use_z _ _
  residual _ _ _ := rfl

def inferred : Var → P.Term Bool
  | .x => hole false
  | .y => app P false (hole true) (hole false)
  | .z => hole true

theorem inferred_ok : Answers (P.embed D) (P.embed C) (inst inferred) := by
  intro i
  constructor
  · refine ⟨_,⟨fun _ => a P i,fun _ => rfl⟩,?_⟩
    simp [inferred,eval]
  · rintro g ⟨θ,e⟩ pre
    rw [funext e] at pre ⊢
    simpa [inferred,eval] using pre

theorem live (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.LiveType P alphabet Γ inv (P.tag inferred) P.result :=
  (Core.fixed_result _ compiled _ _ _).mpr inferred_ok

end JCA.Programs.Replays.Example43
