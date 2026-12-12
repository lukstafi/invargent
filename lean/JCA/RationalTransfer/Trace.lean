import JCA.Construction

namespace JCA.RationalTransfer
open Binary Binary.Problem

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}

/-- These two observations are only witnesses. No universal relevance
    condition is assumed. The tuple uses just the original slot parameters. -/
structure Trace (D : R.Plan) (P : R.Tuple R.Slot) : Prop where
  slots : ∀ s, P.slot s = .hole s
  single : P.Single
  observed : ∀ b, ∃ θ, (∀ s, One (θ s)) ∧ D.premise b (P.subst θ) ∧
    Binary.Problem.conclusion b (P.subst θ)

namespace Trace

variable {D : R.Plan} {P : R.Tuple R.Slot} (h : Trace D P)

/-- If a slot appeared in a protected coordinate, the slot in the other
    row would be a proper subtree of its own finite value. -/
def scope : Scoped P where
  param s := s
  hole := h.slots
  unique e := e
  excluded := by
    intro s c protect occ
    obtain ⟨θ,_,pre,_⟩ := h.observed (!R.group s.owner)
    have e := pre s
    simp only [Plan.value,Bool.eq_not_self,if_false] at e
    have short := protected_smaller D (A := P.subst θ) protect
    rw [← e] at short
    change nodes ((P.coord c).sub θ) < nodes ((P.slot s).sub θ) at short
    rw [h.slots,BinaryJCA.Tree.sub] at short
    exact Nat.not_le_of_gt short (size_sub occ θ)

theorem fixed {b : Bool} {θ : R.Slot → Raw} (pre : D.premise b (P.subst θ)) (s : R.Slot) :
    θ s = h.scope.update D b θ s := by
  have same : h.scope.replace θ = θ := by
    funext t
    exact h.scope.at_param θ t
  rw [Scoped.update,Scoped.instanceAt,same]
  have e := pre s
  change (P.slot s).sub θ = _ at e
  rw [h.slots,BinaryJCA.Tree.sub] at e
  exact e

include h in
/-- The checking slots are fixed to the atom. By protection, every
    remaining slot reads only checking slots and strictly earlier stages. -/
theorem unique {b : Bool} {θ τ : R.Slot → Raw}
    (p : D.premise b (P.subst θ)) (q : D.premise b (P.subst τ)) : θ = τ := by
  have checked (s : R.Slot) (same : R.group s.owner = b) : θ s = τ s := by
    rw [h.fixed p s,h.fixed q s]
    simp [Scoped.update,Plan.value,same]
  have agree (n : Nat) (s : R.Slot) (early : R.stage s.owner < n) : θ s = τ s := by
    induction n generalizing s with
    | zero => omega
    | succ n ih =>
      rw [h.fixed p s,h.fixed q s]
      apply h.scope.update_eq
      intro t available
      rcases available with same | prior
      · exact checked t same
      · exact ih t (by omega)
  exact funext fun s => agree _ s (Nat.lt_succ_self _)

theorem answer (ok : Trace D P) : Answer D P where
  single := ok.single
  witness b := by
    obtain ⟨θ,one,pre,_⟩ := ok.observed b
    exact ⟨θ,one,pre⟩
  relevant b θ _ pre := by
    obtain ⟨τ,_,other,post⟩ := ok.observed b
    rw [ok.unique pre other]
    exact post

end Trace

/-- Canonical proof lists use no parameters beyond the original slots. -/
theorem trace_iff (D : R.Plan) (base : Ground L) :
    (∃ P, Trace D P) ↔ ∃ env, R.Solves env := by
  constructor
  · rintro ⟨P,h⟩
    exact h.answer.solution base
  · rintro ⟨env,sol⟩
    have ans := sol.certificate.answer D
    refine ⟨_,fun _ => rfl,ans.single,?_⟩
    intro b
    obtain ⟨θ,one,pre⟩ := ans.witness b
    exact ⟨θ,one,pre,ans.relevant b θ one pre⟩

end JCA.RationalTransfer
