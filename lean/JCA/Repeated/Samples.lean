import JCA.Repeated.Bare

namespace JCA.Repeated.TapeMachine
open LinearExamples Branching Binary
open JCA.Turing.Diagonal (Decider)

variable {S : Type} {r : S → Nat} (P : Padding r)

theorem fixed {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Turing.Machine Q A) (qs : Cover Q) (as : Cover A) :
    let F := plain M qs as P
    ∃ a : F.V → Pattern r F.V, ∀ w, Plain F.d (F.q w) [a] ↔ M.Halts w := by
  obtain ⟨_,sat⟩ := witness M qs as P
  obtain ⟨a,ok⟩ := mgu_of_holds sat
  exact ⟨a,(plain M qs as P).plain_iff (plain_iff M qs as P) ok⟩

variable [DecidableEq S]

/-- One ordinary implication and one example, with unrestricted
    sharing. Their public names form a finite type. -/
structure Partial {S : Type} (r : S → Nat) where
  V : Type
  vars : Cover V
  d : Constraint r V
  c : Constraint r V
  a : V → Pattern r V

def Partial.Yes (I : Partial r) := Plain I.d I.c [I.a]

def partialQuery (p : Turing.Diagonal.Program) : Partial r :=
  let F := plain p.machine p.statesCover p.alphabet P
  ⟨_,F.vars,F.d,F.q (p.word p.encode),F.pattern⟩

theorem partial_iff (p : Turing.Diagonal.Program) : (partialQuery P p).Yes ↔ p.Self :=
  sample p.machine p.statesCover p.alphabet P (p.word p.encode)

theorem undecidable_partial :
    ¬ ∃ d : Decider, d.Solves (Turing.Diagonal.question (partialQuery P) Partial.Yes) :=
  Turing.Diagonal.undecidable _ _ (partial_iff P)

theorem negative_partial :
    ¬ ∃ t : Turing.Diagonal.Program, t.Language
      (fun w => ¬ Turing.Diagonal.question (partialQuery P) Partial.Yes w) :=
  Turing.Diagonal.negative _ _ (partial_iff P)

end JCA.Repeated.TapeMachine
