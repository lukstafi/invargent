import JCA.Restricted.Semantics

namespace JCA.Restricted
open Programs Pattern Branching

variable {S X : Type} {r : S → Nat}

/-- In the literal MGU declaration form, each residual appears by itself
    at a named position in the previous tuple. -/
structure Residual (P : Program r X) where
  arg : ∀ i, P.β i → X
  field : ∀ i, P.γ i → P.β i
  at_K : ∀ i y, P.K i (arg i y) = hole y
  at_U : ∀ i z, P.U i (field i z) = hole z

namespace Residual
variable {P : Program r X} (A : Residual P)

def D (i : Bool) : Constraint r X :=
  P.xs.items.map fun x => ⟨hole x,(P.K i x).sub (fun y => hole (A.arg i y))⟩

def C (i : Bool) : Constraint r X :=
  (P.beta i).items.map fun y =>
    ⟨hole (A.arg i y),(P.U i y).sub (fun z => hole (A.arg i (A.field i z)))⟩

@[simp] theorem first (i : Bool) (b : P.β i → P.Ty) (y : P.β i) :
    P.introIndices i b (A.arg i y) = b y := by rw [Program.introIndices,A.at_K]; rfl

@[simp] theorem second (i : Bool) (c : P.γ i → P.Ty) (z : P.γ i) :
    P.useIndices i c (A.field i z) = c z := by rw [Program.useIndices,A.at_U]; rfl

def compiles : Compiles P A.D A.C where
  copy := A.field
  residual := A.second
  guard i g := by
    simp only [D,Program.embed,Frames.translate,Holds,List.forall_mem_map,P.xs.complete,
      forall_const,Frames.eqn,← Frames.sub_term,eval_sub]
    change (∀ x, g x = P.introIndices i (fun y => g (A.arg i y)) x) ↔ _
    constructor
    · exact fun e => ⟨_,(funext e).symm⟩
    · rintro ⟨b,rfl⟩ x
      simp only [first]
  use i b := by
    simp only [C,Program.embed,Frames.translate,Holds,List.forall_mem_map,(P.beta i).complete,
      forall_const,Frames.eqn,← Frames.sub_term,eval_sub]
    change (∀ y, P.introIndices i b (A.arg i y) =
      P.useIndices i (fun z => P.introIndices i b (A.arg i (A.field i z))) y) ↔ _
    simp only [first]
    constructor
    · exact fun e => ⟨_,(funext e).symm⟩
    · rintro ⟨c,rfl⟩ y
      simp only [second]

include A

theorem raw (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    HasPrefixAnswer P.univ P.premise P.conclusion ↔ Core.Inhabits P syms Γ inv :=
  P.typable_iff.symm.trans (Core.typing _ A.compiles _ _).symm

end Residual
end JCA.Restricted
