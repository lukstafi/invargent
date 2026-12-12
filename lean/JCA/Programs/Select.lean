import JCA.Programs.Pair

namespace JCA.Programs.Fixed.Pin
open Chains Chains.Controls

/-- A concrete fixed family whose two goals test x against false and
    true. Only the first goal has false = true among its hypotheses. -/
theorem choice (w : Data Bool) :
    (∃ d, (conflict true).Solves d ∧ d () = w) ↔ w = .leaf true := by
  constructor
  · rintro ⟨d,h,rfl⟩
    exact free (h true)
  · rintro rfl
    refine ⟨fun _ => .leaf true,?_,rfl⟩
    intro i
    cases i
    · exact .symm (.hyp (.leaf false,.leaf true) (.head _))
    · exact .refl _

theorem select (w : Data Bool) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.Inhabits (matchOf (conflict true) () w) Core.binary Γ inv ↔ w = .leaf true :=
  (match_iff _ _ _ _ _).trans (choice w)

theorem select_pair (w : Data Bool) :
    (pair (conflict true) ()).accepts (Binary.Signature.ground (word (conflict true) w)) ↔
      w = .leaf true :=
  (fixed _ _ _).trans (choice w)

end JCA.Programs.Fixed.Pin
