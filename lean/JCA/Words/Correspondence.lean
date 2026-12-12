import JCA.Words.Agree
import JCA.Words.Relations

namespace JCA.Words
open Normalize

variable {S X : Type} {rank : S → Nat} (s : Signature rank)
  (mono : ∀ a, rank a ≤ 1) (es : System (Letter rank) X)

abbrev Coordinates (es : System A X) := Wire (Gate.Port (emit 0 es))

def answer (σ : X → List (Letter rank)) : Relation rank (Coordinates es) :=
  s.rep (Gate.restrict (emit 0 es) (valuesOn es σ))

theorem solution_of {σ : X → List (Letter rank)} (h : Satisfies σ es) :
    Solution ((compile es).D s) ((compile es).C s) (answer s es σ) := by
  apply ((compile es).rep_iff s _).mpr
  exact (Gate.batch_iff _ (σ := valuesOn es σ) (fun _ => rfl)).mpr (all_values h)

/-- Two word solutions describe the same answer exactly when they
    agree on the unknowns mentioned in the input. -/
theorem answer_eq {σ τ : X → List (Letter rank)} (h : Satisfies σ es) (k : Satisfies τ es) :
    answer s es σ = answer s es τ ↔ ∀ x ∈ pool es, σ x = τ x := by
  rw [answer,answer,s.rep_inj,same_restrict,emit_iff (all_values h) (all_values k)]
  rfl

include mono

theorem solutions (R : Relation rank (Coordinates es)) :
    Solution ((compile es).D s) ((compile es).C s) R ↔
      ∃ σ, Satisfies σ es ∧ R = answer s es σ := by
  constructor
  · intro h
    obtain ⟨τ,k,rfl⟩ := ((compile es).solutions s mono R).mp h
    let ρ := Gate.extend (emit 0 es) τ
    have eq : Gate.restrict (emit 0 es) ρ = τ := Gate.restrict_extend ..
    have gates : Gate.All ρ (emit 0 es) :=
      (Gate.batch_iff _ (τ := τ) (fun x => (congrFun eq x).symm)).mp k
    have ok := extract gates
    refine ⟨_,ok,?_⟩
    unfold answer
    apply congrArg s.rep
    exact eq.symm.trans (same_restrict.mpr ((emit_iff gates (all_values ok)).mpr
      (fun _ _ => rfl)))
  · rintro ⟨σ,h,rfl⟩
    exact solution_of s es h

theorem principal_iff :
    (∃ R, Principal ((compile es).D s) ((compile es).C s) R) ↔
      ∃ σ, Satisfies σ es ∧ ∀ τ, Satisfies τ es → ∀ x ∈ pool es, σ x = τ x := by
  constructor
  · rintro ⟨R,h,major⟩
    obtain ⟨σ,ok,rfl⟩ := (solutions s mono es R).mp h
    refine ⟨σ,ok,fun τ k => (answer_eq s es ok k).mp ?_⟩
    have other := solution_of s es k
    exact ((compile es).maximal s mono other).2 _ h (major _ other)
  · rintro ⟨σ,h,unique⟩
    refine ⟨_,solution_of s es h,fun T ok => ?_⟩
    obtain ⟨τ,k,rfl⟩ := (solutions s mono es T).mp ok
    rw [(answer_eq s es h k).mpr (unique τ k)]
    exact fun _ => id

end JCA.Words
