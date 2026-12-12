import JCA.Restricted.Search

namespace JCA.Restricted
open Programs Pattern

variable {S X H : Type} {r : S → Nat} (P : Program r X)

/-- Each γ may be instantiated by a *term* that reads the parameters
    of the outer scheme and the β tuple of the current opening. -/
abbrev Plan (H : Type) := ∀ i, P.γ i → P.Term (H ⊕ P.β i)

def Calls (Q : X → P.Term H) (a : Plan P H) :=
  ∀ i θ b, (fun x => (Q x).eval θ) = P.introIndices i b →
    P.useIndices i (fun z => (a i z).eval (Sum.elim θ b)) = b

variable [DecidableEq S] [DecidableEq H] [∀ i, DecidableEq (P.β i)]
    [∀ i, DecidableEq (P.γ i)] (Q : X → P.Term H)

/-- On opening Kᵢ, the MGU describes every possible β tuple. At each
    occurrence of a γ in Uᵢ, read its image in this tuple. -/
def synthesize : Plan P H := fun i =>
  match Decision.unify (joint P Q i) with
  | none => fun _ => P.result
  | some μ => Maximal.proposed P.R (tuple (P.beta i) (use P i))
      (tuple (P.beta i) (fun y => μ (.inr y)))

theorem calls (ok : Accept P Q) : Calls P Q (synthesize P Q) := by
  intro i θ b e
  have sat := (joint_iff P Q i (Sum.elim θ b)).mpr e
  have h := (checkRow_iff P Q i).mpr (ok i)
  rw [checkRow] at h
  unfold synthesize
  cases run : Decision.unify (joint P Q i) with
  | none =>
    rw [run] at h
    contradiction
  | some μ =>
    rw [run] at h
    have m := Decision.unify_mgu run
    obtain ⟨σ,eq⟩ := (Maximal.match_iff P.alphabet _ _).mp
      ((Maximal.covers_iff P.alphabet P.R _ _).mp h)
    funext y
    have bound := Maximal.proposed_ok P.R _ _ eq ((P.beta i).key y)
    simp only [tuple,Roster.at_key] at bound
    have value := congrArg (eval (Sum.elim θ b)) bound
    rw [eval_sub] at value
    exact value.trans (congrFun (m.ground sat) (.inr y))

omit [DecidableEq S] [DecidableEq H] [∀ i, DecidableEq (P.β i)]
    [∀ i, DecidableEq (P.γ i)] in
theorem plan (ok : Accept P Q) : ∃ a, Calls P Q a := by
  classical
  exact ⟨_,calls P Q ok⟩

end JCA.Restricted
