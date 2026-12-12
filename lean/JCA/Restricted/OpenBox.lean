import JCA.Restricted.Band

namespace JCA.Restricted.Shallow
open Binary Binary.Signature Pattern Branching Programs
open Maximal.Relax (terms root_mem)

variable {X Y H : Type}

namespace Spec
variable (A : Spec X Y) [DecidableEq X] [DecidableEq Y]

local notation "P" => A.program
local notation "T" => A.program.Ty

def Fits (R : Relation (P).rank A.Public) :=
  ∀ i, (∃ u t, R (A.read i u t)) ∧ ∀ u t, R (A.read i u t) → A.Diagonal i t

def pull (q : (P).Term H) (g : A.Public → T) := ∃ θ, A.box g = q.eval θ

theorem pull_iff (q : Unit → (P).Term H) :
    Accept P q ↔ A.Fits (A.pull (q ())) := by
  constructor
  · intro ok i
    constructor
    · obtain ⟨_,⟨θ,h⟩,b,e⟩ := (ok i).1
      exact ⟨_,_,θ,(A.intro_eq i b).symm.trans ((e ()).symm.trans (h ()))⟩
    · rintro u t ⟨θ,h⟩
      let b : A.Field → T := Sum.elim u (fun _ => t)
      exact (A.use_iff i b).mp ((ok i).2 _ ⟨θ,fun _ => (A.intro_eq i b).trans h⟩ b rfl)
  · intro ok i
    constructor
    · obtain ⟨u,t,θ,h⟩ := (ok i).1
      let b : A.Field → T := Sum.elim u (fun _ => t)
      exact ⟨(P).introIndices i b,⟨θ,fun _ => (A.intro_eq i b).trans h⟩,b,fun _ => rfl⟩
    · rintro _ ⟨θ,h⟩ b rfl
      exact (A.use_iff i b).mpr ((ok i).2 _ _ ⟨θ,(A.intro_eq i b).symm.trans (h ())⟩)

def extract (q : (P).Term H) : Constraint (P).rank (A.Public ⊕ H) :=
  [⟨A.tuple (fun v => hole (.inl v)),q.sub (fun h => hole (.inr h))⟩]

theorem extract_eq (q : (P).Term H) : projects (A.extract q) = A.pull q := by
  funext g
  apply propext
  simp only [pull,extract,projects,Holds,List.mem_singleton,forall_eq,
    eval_sub,tuple_eval,eval,Sum.elim_inl,Sum.elim_inr]

theorem pack_eq (Q : A.Public → (P).Term H) : A.pull (A.tuple Q) = inst Q := by
  funext g
  apply propext
  simp only [pull,tuple_eval,inst]
  exact exists_congr fun _ => ⟨fun e => congrFun (A.box_inj e),fun h => congrArg _ (funext h)⟩

theorem unpack (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.Inhabits P syms Γ inv ↔
      ∃ (H : Type) (Q : A.Public → (P).Term H), A.Fits (inst Q) := by
  rw [← exists_iff]
  constructor
  · rintro ⟨H,q,ok⟩
    rw [pull_iff,← extract_eq] at ok
    obtain ⟨_,_,sat⟩ := (ok false).1
    obtain ⟨Q,pres⟩ := presents_of_sat sat
    rw [pres.eq] at ok
    exact ⟨_,_,ok⟩
  · rintro ⟨H,Q,h⟩
    refine ⟨H,fun _ => A.tuple Q,?_⟩
    rwa [pull_iff,pack_eq]

end Spec
end JCA.Restricted.Shallow
