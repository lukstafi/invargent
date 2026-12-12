import JCA.Repeated.Compile
import JCA.Repeated.Semi

namespace JCA.Repeated
open Binary Branching LinearExamples

variable {X Y S Q : Type} {r : S → Nat} {p : Nat}

namespace Template

def onInput (T : Template X r p) (f : Y → X) : Template Y r p where
  inputs := T.inputs
  premise := T.premise
  conclusion y := T.conclusion (f y)

theorem on_asked (T : Template X r p) (f : Y → X) (y : Y) :
    (T.onInput f).Asked y ↔ T.Asked (f y) := Iff.rfl

theorem on_shape (T : Template X r p) (f : Y → X) (y : Y) :
    (T.onInput f).Shape y ↔ T.Shape (f y) := Iff.rfl

theorem on_split (T : Template X r p) (f : Y → X) (y : Y) :
    (T.onInput f).Split y ↔ T.Split (f y) := Iff.rfl

end Template

namespace Program

variable [DecidableEq Q] (F : Program Q) (qs : Cover Q) (P : Padding r)

def input (n : Nat) := enter ⟨F.entry,n,0⟩

def family :=
  ((F.compile qs).template (History.alphabet qs) P).onInput F.input

theorem reduction (n : Nat) :
    (F.family qs P).Asked n ↔ F.Accepts n :=
  (Template.on_asked _ _ n).trans
    (((F.compile qs).reduction (History.alphabet qs) P (F.input n)).trans (F.run_iff qs _))

theorem shape (n : Nat) : (F.family qs P).Shape n :=
  (Template.on_shape _ _ n).mpr ((F.compile qs).shape (History.alphabet qs) P _)

theorem split (n : Nat) : (F.family qs P).Split n :=
  (Template.on_split _ _ n).mpr ((F.compile qs).split (History.alphabet qs) P _)

include qs P in
/-- For every finite program, one implication family suffices for
    its entire unary halting set. All examples in that family coincide. -/
theorem fixed :
    ∃ p, ∃ T : Template Nat r p, ∀ n,
      (Prefix (U 6 p) T.premise (T.conclusion n) [T.exampleTree] ↔
        ∃ k, F.stops k ⟨F.entry,n,0⟩ = true) ∧ T.Shape n ∧ T.Split n :=
  ⟨_,F.family qs P,fun n =>
    ⟨(F.reduction qs P n).trans (F.halts_iff _),F.shape qs P n,F.split qs P n⟩⟩

theorem search_iff [DecidableEq S] (letters : Cover S) (n : Nat) :
    (∃ k, ((F.family qs P).search letters.items n k).isSome = true) ↔
      ∃ k, F.stops k ⟨F.entry,n,0⟩ = true :=
  ((F.family qs P).search_iff letters.items letters.complete P.alphabet n).trans
    ((F.reduction qs P n).trans (F.halts_iff _))

end Program
end JCA.Repeated
