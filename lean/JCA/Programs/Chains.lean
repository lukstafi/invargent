import JCA.Programs.Translation
import JCA.Branching.Padding
import JCA.Chains.Reduction
import JCA.Instance.Witness

namespace JCA.Programs
open Pattern Branching Binary.Signature
variable {X : Type}

namespace Program
variable (P : Program arity X)

def padding : Padding P.rank where
  a := .original false
  f := .original true
  zero := rfl
  branch := Nat.le_refl _

theorem old_symbols : P.extend = P.padding.pad := by
  have frame : P.extend.frame = P.padding.pad.frame := by
    funext g
    cases g with
    | false =>
      simp only [extend,padding,Padding.pad,Padding.null]
      congr 1; funext j; exact nomatch j
    | true =>
      simp only [extend,padding,Padding.pad,Padding.pair]
      congr 1; funext j
      rcases two j with rfl | rfl <;> rfl
  exact congrArg Frames.mk frame

/-- Over one constant and one binary symbol, adding T, E₁, E₂, R and
    the arrow preserves answer existence in both directions. -/
theorem extension (D C : Bool → Constraint arity X) :
    HasAnswer (P.embed D) (P.embed C) ↔ HasAnswer D C := by
  unfold embed
  rw [P.old_symbols]
  exact P.padding.extension rfl D C

end Program

theorem Compiles.binary {P : Program arity X} {D C : Bool → Constraint arity X}
    (A : Compiles P D C) : P.Typable ↔ HasAnswer D C :=
  A.translation.trans (P.extension D C)

variable {G I H : Type} {L : Binary.Layout (G ⊕ I)} {R : Binary.Problem L H}
    [DecidableEq I] (E : R.Index)

theorem feasible_binary : Feasible E.D E.C := by
  intro i
  obtain ⟨v,_,one,pre,post⟩ := E.individual i (fun _ => .a) (fun _ => trivial)
  exact ⟨_,(holds_iff (E.reduce_single i).1 one).mpr pre,
    (holds_iff (E.reduce_single i).2 one).mpr post⟩

noncomputable def declarations :=
  prepare (Roster.ofCover E.variables) (feasible_binary E)

theorem generated : (declarations E).program.Typable ↔ HasAnswer E.D E.C :=
  (declarations E).compiles.binary

variable {J K : Type} [DecidableEq J] [DecidableEq K] (M : Chains.System J K X)

/-- From SREU with ground hypotheses to the constraints of one match.
    Even a negative instance gives usable constructor declarations. -/
theorem reduction :
    (declarations M.compile).program.Typable ↔ ∃ d, M.Solves d :=
  (generated M.compile).trans M.reduction

theorem normalized :
    let P := (declarations M.compile).program
    HasPrefixAnswer P.univ P.premise P.conclusion ↔ ∃ d, M.Solves d :=
  (declarations M.compile).program.typable_iff.symm.trans (reduction M)

end JCA.Programs
