import JCA.BinaryCode.Wide.Answer
import JCA.BinaryCode.Wide.Size
import JCA.RationalWire.Search

namespace JCA.BinaryCode.Branching
open RationalReplay RationalWire

variable {S X I C : Type} {r : S → Nat} (L : Branching r)
    [DecidableEq I] [DecidableEq C] [DecidableEq X] (M : Chains.System I C X)

/-- Search over the two letters and widen only the successful equation.
    No enumeration or decidable equality of the target alphabet is needed. -/
def find (n : Nat) := (RationalWire.find M n).map L.equation

theorem find_iff : (∃ n, (L.find M n).isSome = true) ↔ (L.source M).Yes := by
  rw [L.rational,← RationalWire.search_iff]
  simp [find]

theorem find_infinite : (∃ n, (L.find M n).isSome = true) ↔ (L.source M).Unrestricted :=
  (L.find_iff M).trans (L.source M).same.symm

attribute [local instance] Programs.Fixed.sameSlot
set_option synthInstance.maxSize 1024

theorem find_sound {n : Nat} {e} (hit : L.find M n = some e) :
    L.Selected e.lhs ∧ L.Selected e.rhs ∧
      ∀ b, Satisfies [(L.source M).D b] [(L.source M).C b] (Rational.projects [e]) := by
  obtain ⟨d,ok,rfl⟩ := Option.map_eq_some'.mp hit
  refine ⟨L.selected _,L.selected _,?_⟩
  rw [L.widen_source]
  exact (L.packed_iff _ _).mpr
    (RationalSearch.packed_sound bits (RationalWire.variables M) minimal (smallest M) ok)

theorem find_sound_infinite {n : Nat} {e} (hit : L.find M n = some e) :
    L.Selected e.lhs ∧ L.Selected e.rhs ∧
      ∀ b, Infinite.Satisfies [(L.source M).D b] [(L.source M).C b]
        (Infinite.projects [e]) := by
  simp only [Infinite.satisfies_iff]
  exact L.find_sound M hit

/-- An answer of any shape implies an answer using only the two chosen
    symbols and one equation, valid in both semantics. -/
theorem selected_answer (h : (L.source M).Yes) :
    ∃ n e, L.find M n = some e ∧ L.Selected e.lhs ∧ L.Selected e.rhs ∧
      ∀ b, Satisfies [(L.source M).D b] [(L.source M).C b] (Rational.projects [e]) ∧
        Infinite.Satisfies [(L.source M).D b] [(L.source M).C b] (Infinite.projects [e]) := by
  obtain ⟨n,hit⟩ := (L.find_iff _).mpr h
  obtain ⟨e,ok⟩ := Option.isSome_iff_exists.mp hit
  obtain ⟨a,b,c⟩ := L.find_sound M ok
  exact ⟨n,e,ok,a,b,fun i => ⟨c i,(L.find_sound_infinite M ok).2.2 i⟩⟩

end JCA.BinaryCode.Branching
