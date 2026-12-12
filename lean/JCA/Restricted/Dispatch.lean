import JCA.Restricted.Greatest
import JCA.Restricted.Bound

namespace JCA.Restricted
open Programs

variable {S X : Type} {r : S → Nat} (P : Program r X)
    [DecidableEq S] [DecidableEq X] [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]

inductive Outcome (A : Type)
  | outside
  | no
  | yes (a : A)

def classify : Option Bool :=
  if pinned P false then some false else if pinned P true then some true else none

omit [DecidableEq S] [DecidableEq X] [∀ i, DecidableEq (P.β i)]
    [∀ i, DecidableEq (P.γ i)] in
theorem selected {i} (h : classify P = some i) : pinned P i = true := by
  unfold classify at h
  split at h
  · cases h; assumption
  · split at h
    · cases h; assumption
    · contradiction

def choose : Option (Option (X → P.Term Nat)) :=
  match classify P with
  | some i => some (search P (good P i))
  | none => if independent P then some (search P (mask P)) else none

def run : Outcome (X → P.Term Nat) :=
  match choose P with
  | some (some q) => .yes q
  | some none => .no
  | none => .outside

theorem outside : run P = .outside ↔
    ¬ Pinned P false ∧ ¬ Pinned P true ∧ ¬ Independent P := by
  unfold run choose classify
  simp only [← independent_iff,← pinned_iff]
  cases pinned P false <;> cases pinned P true <;> cases independent P <;> simp <;>
    split <;> simp_all

theorem yes {Q} (h : run P = .yes Q) : Accept P Q := by
  have accepted {Y : Type} (m : X → P.Term Y) (ok : search P m = some Q) : Accept P Q :=
    (check_iff _ _).mp (List.find?_some ok)
  unfold run at h
  split at h
  · rename_i q ok
    cases h
    unfold choose at ok
    split at ok
    · exact accepted _ (Option.some.inj ok)
    · split at ok
      · exact accepted _ (Option.some.inj ok)
      · contradiction
  · contradiction
  · contradiction

theorem no (h : run P = .no) (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    ¬ Core.Inhabits P syms Γ inv := by
  intro live
  unfold run at h
  split at h
  · contradiction
  · rename_i ok
    unfold choose at ok
    split at ok
    · rename_i i e
      have yes := (pinned_solve P syms Γ inv (selected P e)).mpr live
      rw [Option.some.inj ok] at yes
      contradiction
    · split at ok
      · rename_i e
        have yes := (independent_solve P syms Γ inv e).mpr live
        rw [Option.some.inj ok] at yes
        contradiction
      · contradiction
  · contradiction

theorem yes_core {Q} (h : run P = .yes Q)
    (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.LiveType P syms Γ inv (P.tag Q) P.result :=
  (accepts_iff P syms Γ inv _).mp (yes P h)

theorem run_iff (inside : Pinned P false ∨ Pinned P true ∨ Independent P)
    (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    (∃ Q, run P = .yes Q) ↔ Core.Inhabits P syms Γ inv := by
  constructor
  · rintro ⟨Q,h⟩
    exact (exists_iff P syms Γ inv).mp ⟨_,Q,yes P h⟩
  · intro live
    cases e : run P with
    | yes q => exact ⟨q,rfl⟩
    | outside =>
      obtain ⟨l,r,t⟩ := (outside P).mp e
      exact (inside.elim l (fun x => x.elim r t)).elim
    | no => exact (no P e syms Γ inv live).elim

theorem run_raw {D C} (A : Compiles P D C) (syms : Roster S)
    (inside : Pinned P false ∨ Pinned P true ∨ Independent P)
    (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    (∃ Q, run P = .yes Q) ↔ P.Typable :=
  (run_iff P inside syms Γ inv).trans (Core.typing _ A _ _)

end JCA.Restricted
