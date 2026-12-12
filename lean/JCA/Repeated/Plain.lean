import JCA.Repeated.Fixed
import JCA.Programs.Enumerate

namespace JCA.Repeated
open LinearExamples

variable {V S : Type} {r : S → Nat} {H : Constraint r V} {a : V → Pattern r V}

theorem as_plain (d c : Constraint r V) (ok : MGU H a) :
    Plain d c [a] ↔ HasAnswer (branches d H) (branches c []) := by
  constructor
  · rintro ⟨X,E,ord,ex⟩
    refine ⟨X,E,?_⟩
    rintro (_|_)
    · exact ord ()
    · obtain ⟨g,mem,hit⟩ := ex _ (.head _)
      exact ⟨⟨g,mem,(ok.instances _).mpr hit⟩,fun _ _ _ _ no => nomatch no⟩
  · rintro ⟨X,E,ans⟩
    refine ⟨X,E,fun _ => ans false,?_⟩
    intro e mem
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨g,yes,hit⟩ := (ans true).1
    exact ⟨g,yes,(ok.instances _).mp hit⟩

namespace CM2
open Binary Branching Fixed

variable (M : Code) (P : Padding r)

theorem satisfiable : ∃ v, Holds (Fixed.H (anchor M) P true) v := by
  let x : Point := ⟨M.length,0,0⟩
  have halts : Terminates M x := ⟨x,.same _,List.getElem?_eq_none (Nat.le_refl _)⟩
  obtain ⟨_,_,ans⟩ := (uniform_example M P x).mpr halts
  obtain ⟨v,_,hit⟩ := (ans true).1
  exact ⟨v,hit⟩

theorem plain_iff {a} (ok : MGU (Fixed.H (anchor M) P true) a) (x : Point) :
    Plain (D (anchor M) P false) (row M P x) [a] ↔ Terminates M x := by
  have same : branches (D (anchor M) P false) (Fixed.H (anchor M) P true) = Fixed.H (anchor M) P := by
    funext i; cases i <;> rfl
  rw [as_plain _ _ ok,same,uniform_example]

include P in
/-- One fixed partial tuple suffices without a prefix. This arm of
    the construction imposes no multiplicity bound on its blanks. -/
theorem plain :
    ∃ V : Type, ∃ _ : Cover V, ∃ d : Constraint r V, ∃ a : V → Pattern r V,
      ∃ q : Point → Constraint r V, d.length = 1 ∧ ∀ x,
        (q x).length = 1 ∧ (Plain d (q x) [a] ↔ Terminates M x) := by
  obtain ⟨v,ok⟩ := satisfiable M P
  obtain ⟨a,mgu⟩ := mgu_of_holds ok
  exact ⟨_,(anchor M).compile.variables,D (anchor M) P false,a,row M P,(P.shape _ _).1,
    fun x => ⟨(Fixed.shape (anchor M) (rigid M x).lhs P false).2.1,plain_iff M P mgu x⟩⟩

attribute [local instance] Programs.Fixed.sameSlot

variable [DecidableEq S]

/-- Compute that tuple by unifying the fixed second premise once. -/
def examplePattern :=
  (Decision.unify (Fixed.H (anchor M) P true)).getD Pattern.hole

theorem plain_reduction (x : Point) :
    Plain (D (anchor M) P false) (row M P x) [examplePattern M P] ↔ Terminates M x := by
  apply plain_iff
  obtain ⟨a,eq⟩ := Option.isSome_iff_exists.mp
    ((Decision.unify_iff P.alphabet.base _).mpr (satisfiable M P))
  rw [examplePattern,eq,Option.getD_some]
  exact Decision.unify_mgu eq

end CM2
end JCA.Repeated
