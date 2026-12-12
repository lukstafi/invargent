import JCA.Restricted.Exact
import JCA.Restricted.FlatSolver

namespace JCA.Restricted
open Programs Pattern

variable {S X H : Type} {r : S → Nat} (P : Program r X)

variable (syms : Roster S)

/-- The combined decision domain, with no conditions on unused
    parameters in either constructor. -/
def Inside :=
  Pinned P false ∨ Pinned P true ∨ Independent P ∨ Flat.Tests P

variable [DecidableEq S] [DecidableEq X] [∀ i, DecidableEq (P.β i)]
    [∀ i, DecidableEq (P.γ i)]

def solve : Outcome (X → P.Term Nat) :=
  match run P with
  | .outside =>
    if Flat.tests P then
      match Flat.solve P syms with
      | some q => .yes q
      | none => .no
    else .outside
  | v => v

theorem solve_outside : solve P syms = .outside ↔ ¬ Inside P := by
  have eq : ¬ Inside P ↔ run P = .outside ∧ Flat.tests P ≠ true := by
    simp only [Inside,outside,ne_eq,Flat.tests_iff,not_or,and_assoc]
  rw [eq,solve]
  cases run P <;> cases Flat.tests P <;> cases Flat.solve P syms <;> simp

theorem solve_sound {Q} (h : solve P syms = .yes Q) : Accept P Q := by
  unfold solve at h
  cases first : run P with
  | yes q =>
    rw [first] at h
    cases h
    exact yes P first
  | no => rw [first] at h; contradiction
  | outside =>
    rw [first] at h
    dsimp only at h
    split at h
    · split at h
      · rename_i q e
        cases h
        exact Flat.accepted P syms e
      · contradiction
    · contradiction

theorem solve_negative (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant)
    (h : solve P syms = .no) : ¬ Core.Inhabits P syms Γ inv := by
  unfold solve at h
  cases first : run P with
  | yes q => rw [first] at h; contradiction
  | no => exact no P first syms Γ inv
  | outside =>
    rw [first] at h
    dsimp only at h
    split at h
    · rename_i e
      split at h
      · contradiction
      · rename_i none
        intro live
        have got := (Flat.solve_iff P syms ((Flat.tests_iff P).mp e) Γ inv).mpr live
        rw [none] at got
        contradiction
    · contradiction

theorem solve_core (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) (inside : Inside P) :
    (∃ Q, solve P syms = .yes Q) ↔ Core.Inhabits P syms Γ inv := by
  constructor
  · rintro ⟨Q,h⟩
    exact (exists_iff _ _ _ _).mp ⟨_,Q,solve_sound _ _ h⟩
  · intro h
    cases e : solve P syms with
    | outside => exact ((solve_outside _ _).mp e inside).elim
    | no => exact (solve_negative _ _ _ _ e h).elim
    | yes _ => exact ⟨_,rfl⟩

theorem solve_prefix (inside : Inside P) :
    (∃ Q, solve P syms = .yes Q) ↔ HasPrefixAnswer P.univ P.premise P.conclusion :=
  (solve_core P syms (fun _ _ => False) (fun _ => True) inside).trans
    (Equivalence.raw _ _ _ _).symm

theorem solution {Q} (h : solve P syms = .yes Q)
    (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.LiveType P syms Γ inv (P.tag Q) P.result ∧
      P.Solution (Plan.install P Q P.result (synthesize P Q)) := by
  have ok := solve_sound P syms h
  exact ⟨(accepts_iff _ _ _ _ _).mp ok,Plan.accepted _ _ _ _ ok (calls P Q ok) (by simp)⟩

end JCA.Restricted
