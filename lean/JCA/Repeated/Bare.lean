import JCA.Repeated.Undecidable

namespace JCA.Repeated
open Branching Binary LinearExamples

namespace Fixed

variable {I C X S : Type} [DecidableEq I] [DecidableEq C] {r : S → Nat}

/-- The fixed witness condition has a solution even if the entire
    input language is empty. Use each right side as its own left side. -/
theorem sat (B : Chains.System I C X) (P : Padding r) : ∃ v, Holds (H B P true) v := by
  have ok : ∃ d, (setLeft B B.rhs).Solves d := ⟨fun _ => .leaf B.base,fun _ => .refl _⟩
  obtain ⟨_,_,ans⟩ := (one B B.rhs P).mpr ok
  obtain ⟨v,_,hit⟩ := (ans true).1
  exact ⟨v,hit⟩

end Fixed

namespace TapeMachine
open JCA.Turing.Diagonal (Decider)

variable {S Q A : Type} {r : S → Nat} [DecidableEq Q] [DecidableEq A]
  (M : Turing.Machine Q A) (qs : Cover Q) (as : Cover A) (P : Padding r)

theorem witness :
    let F := plain M qs as P
    ∃ v, Holds F.h v :=
  Fixed.sat (Rigid.system (engine M).diagram (moves qs as) (views qs as) (checks qs as)
    .last .last (.atom .last)) P

theorem sample [DecidableEq S] (w : List A) :
    let F := plain M qs as P
    Plain F.d (F.q w) [F.pattern] ↔ M.Halts w := by
  let F := plain M qs as P
  letI := F.eq
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp
    ((Decision.unify_iff P.alphabet.base F.h).mpr (witness M qs as P))
  apply F.plain_iff (plain_iff M qs as P)
  change MGU F.h F.pattern
  simp only [Pair.pattern,hit,Option.getD_some]
  exact Decision.unify_mgu hit

structure Bare {S : Type} (r : S → Nat) where
  V : Type
  vars : Cover V
  d : Constraint r V
  e : Constraint r V
  h : Constraint r V
  c : Constraint r V
  q : Constraint r V

def Bare.Two (B : Bare r) := HasAnswer (branches B.d B.e) (branches B.q B.c)
def Bare.One (B : Bare r) := HasAnswer (branches B.d B.h) (branches B.q [])

def bare (p : Turing.Diagonal.Program) : Bare r :=
  let F := plain p.machine p.statesCover p.alphabet P
  ⟨_,F.vars,F.d,F.e,F.h,F.c,F.q (p.word p.encode)⟩

theorem bare_iff (p : Turing.Diagonal.Program) :
    ((bare P p).Two ↔ p.Self) ∧ ((bare P p).One ↔ p.Self) :=
  ((plain_iff p.machine p.statesCover p.alphabet P).2.2.2.2 (p.word p.encode)).2

theorem undecidable_two :
    ¬ ∃ d : Decider, d.Solves (Turing.Diagonal.question (bare P) Bare.Two) :=
  Turing.Diagonal.undecidable _ _ (fun p => (bare_iff P p).1)

theorem undecidable_one :
    ¬ ∃ d : Decider, d.Solves (Turing.Diagonal.question (bare P) Bare.One) :=
  Turing.Diagonal.undecidable _ _ (fun p => (bare_iff P p).2)

end TapeMachine
end JCA.Repeated
