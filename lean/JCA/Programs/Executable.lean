import JCA.Programs.AllResults
import JCA.Programs.Premise

namespace JCA.Programs.Fixed
open Binary Chains

variable {I C X : Type} [DecidableEq I] [DecidableEq C] [DecidableEq X] (M : System I C X)

/-- Compute the four constructor declarations directly from the binary
    reduction. This bypasses the choice of unification runs. -/
def compile := program M.compile M.augment.leftGoal

theorem executable (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.Inhabits (compile M) Core.binary Γ inv ↔ ∃ d, M.Solves d := by
  rw [compile,typing M.compile _ Γ inv (atom none M.base)]
  exact (M.augment.chains none).trans (exists_congr M.augment_iff)

theorem exact_result {H : Type} {s t : (compile M).Term H}
    {Γ : InvarGenT.Env} {inv : InvarGenT.Invariant}
    (live : Core.LiveType (compile M) Core.binary Γ inv s t) : t = (compile M).result :=
  Core.only_result (fixed_guards M.compile M.augment.leftGoal _)
    (compiles M.compile M.augment.leftGoal) Core.binary live

namespace Pin
variable (x : X) (w : Data C)

/-- The four representations agree on existence for each input. -/
theorem interfaces (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    let t := Signature.ground (word M w)
    let yes := ∃ d, M.Solves d ∧ d x = w
    ((pair M x).accepts t ↔ yes) ∧ ((moved M x).tests t ↔ yes) ∧
      ((matchOf M x w).Typable ↔ yes) ∧
      (Core.Inhabits (matchOf M x w) Core.binary Γ inv ↔ yes) :=
  ⟨fixed M x w,premise M x w,
    ((compiles (E M x) (left M x w)).binary.trans (instance_iff M x w)),match_iff M x w Γ inv⟩

theorem exact_result {H : Type} {s t : (matchOf M x w).Term H}
    {Γ : InvarGenT.Env} {inv : InvarGenT.Invariant}
    (live : Core.LiveType (matchOf M x w) Core.binary Γ inv s t) :
    t = (matchOf M x w).result :=
  Core.only_result (fixed_guards (E M x) (left M x w) _)
    (compiles (E M x) (left M x w)) Core.binary live

end Pin
end JCA.Programs.Fixed
