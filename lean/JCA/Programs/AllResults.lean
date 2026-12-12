import JCA.Programs.ReplayResult
import JCA.Programs.Explicit

namespace JCA.Programs
open Branching Binary Binary.Signature Pattern

variable {X G I H B : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq I] {P : Program arity X} {D C : Bool → Constraint arity X} (E : R.Index)

def SameGuards (P : Program arity X) (D : Bool → Constraint arity X) (f : R.Var → X) :=
  ∀ i (g : P.Indices), Holds (P.embed D i) g ↔
    Holds (P.padding.rows E.D i) (fun x => g (f x))

theorem original (P : Program arity R.Var) : SameGuards E P E.D id := by
  intro i g
  unfold Program.embed
  rw [P.old_symbols]
  rfl

theorem fixed_guards (l : I → Source L H) (P : Program arity R.Var) :
    SameGuards (Fixed.index E l) P (Fixed.D E l) (Fixed.toOld l) := by
  intro i g
  rw [Program.embed,Fixed.D,Fixed.holds_relabel,P.old_symbols]
  rfl

variable {E} {f : R.Var → X} (same : SameGuards E P D f) (A : Compiles P D C)

include same A

theorem Core.only_result (syms : Roster Bool) {Γ : InvarGenT.Env} {inv : InvarGenT.Invariant}
    {s t : P.Term B} (live : LiveType P syms Γ inv s t) : t = P.result := by
  obtain ⟨Q,rfl⟩ := domain _ _ live
  obtain ⟨ok,ret⟩ := (exact_type syms A _ _ _ _).mp live
  have compatible : P.padding.Compatible E (fun x => Q (f x)) := by
    intro i
    obtain ⟨g,⟨θ,e⟩,pre⟩ := (ok i).1
    rw [funext e] at pre
    exact ⟨θ,(same _ _).mp pre⟩
  exact P.must_return E compatible (fun θ i h => ret θ i ((same _ _).mpr h))

theorem Compiles.only_result {F : Constraint P.rank (P.Id ⊕ B)} (ok : P.Solution F)
    {s u : P.Ty} (h : P.Pair F s u) : u = P.R := by
  obtain ⟨Q,pres,_⟩ := Program.realize ok
  have a := A.answer ok pres
  have compatible : P.padding.Compatible E (fun x => P.extract Q (f x)) := by
    intro i
    obtain ⟨g,⟨θ,e⟩,pre⟩ := (a i).1
    rw [funext e] at pre
    exact ⟨θ,(same _ _).mp pre⟩
  have result : Q (P.pos .ret) = P.result := by
    apply P.must_return E compatible
    intro θ i pre
    have m := (Program.range_pair ok pres _ _).mpr ⟨θ,rfl,rfl⟩
    exact (A.on_case ok m i ((same _ _).mpr pre)).2
  obtain ⟨θ,_,rfl⟩ := (Program.range_pair ok pres _ _).mp h
  rw [result]
  simp

end JCA.Programs
