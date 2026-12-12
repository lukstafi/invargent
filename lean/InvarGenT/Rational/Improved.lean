import InvarGenT.Rational.Cover
import InvarGenT.Rational.Bridge

namespace InvarGenT.Rational
open Symbolic (Request Result)
variable {M : Numbers} {Γ : Type}

namespace Query

/-- Proposed guard. Keep the existing fallback when the robust
    fragment does not apply. -/
def improve (p : Query Γ) (raw : Result) :=
  if p.robust true then raw else p.facts.filter raw

theorem improve_correct (order : M.Positive) (arch : M.Archimedean) {p : Query Γ}
    {raw : Result} (solver : Accurate (p.Sat M) raw) :
    Accurate (p.Sat M.fractions) (p.improve raw) := by
  unfold improve
  split
  · rename_i yes
    rwa [robust_sat order arch yes]
  · exact filter_correct M p.conservative solver

theorem preserves (p : Query Γ) (raw : Result) (ok : p.facts.filter raw ≠ .unknown) :
    p.improve raw = p.facts.filter raw := by
  unfold improve
  split
  · cases raw <;> simp [Facts.filter] at ok ⊢ <;> split <;> simp_all
  · rfl

end Query

def improved (M : Numbers) (raw : Request (arithmetic M.fractions) → Result)
    (r : Request (arithmetic M.fractions)) : Result :=
  (send r Integers .start).improve (raw r)

theorem improved_accurate (order : M.Positive) (arch : M.Archimedean)
    {raw : Request (arithmetic M.fractions) → Result}
    (solver : ∀ r, Accurate ((send r Integers .start).Sat M) (raw r))
    (r : Request (arithmetic M.fractions)) : Accurate r.Sat (improved M raw r) := by
  have accurate := Query.improve_correct order arch (solver r)
  rwa [send_iff] at accurate

theorem improved_trusted (order : M.Positive) (arch : M.Archimedean)
    {raw : Request (arithmetic M.fractions) → Result}
    (solver : ∀ r, Accurate ((send r Integers .start).Sat M) (raw r)) :
    Symbolic.Trusted (improved M raw) := by
  constructor
  · intro q no
    have h := improved_accurate order arch solver (.counter q)
    rw [no] at h; exact h
  · intro p yes
    have h := improved_accurate order arch solver (.model p)
    rw [yes] at h; exact h

theorem checked_improved (order : M.Positive) (arch : M.Archimedean)
    {raw : Request (arithmetic M.fractions) → Result}
    (solver : ∀ r, Accurate ((send r Integers .start).Sat M) (raw r))
    {p : Symbolic.Form (arithmetic M.fractions)}
    (ok : Symbolic.check (constants M.fractions) (improved M raw) p)
    (ρ : Env M.fractions) :
    Symbolic.Form.Holds () ρ p :=
  Symbolic.sound (improved_trusted order arch solver) ok () ρ

end InvarGenT.Rational
