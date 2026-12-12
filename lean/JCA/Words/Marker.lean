import JCA.Words.Chain

namespace JCA.Words
open Pattern

variable {S H : Type} {rank : S → Nat}

structure Signature (rank : S → Nat) where
  a : S
  arity : rank a = 0
  g : Letter rank

namespace Signature
variable (s : Signature rank)

def base : Tree rank := .node s.a fun i => Fin.elim0 (Fin.cast s.arity i)
def tip := next s.g s.base

theorem diff : s.a ≠ s.g.val := by
  intro h
  have := s.arity
  rw [h,s.g.property] at this
  contradiction

theorem distinct : s.base ≠ s.tip := fun eq => s.diff (Tree.node.inj eq).1

/-- Two separate witness rows force a bare parameter independently of
    the number of word variables. -/
theorem bare {m : Pattern rank H} {θ φ : H → Tree rank}
    (first : m.eval θ = s.base) (second : m.eval φ = s.tip) :
    ∃ p, m = .hole p := by
  cases m with
  | hole p => exact ⟨p,rfl⟩
  | node a children =>
    exact (s.diff ((Tree.node.inj first).1.symm.trans (Tree.node.inj second).1)).elim

/-- The first premise excludes the marker from z. The second would
    leave the marker free if it did not occur in y. -/
theorem forced {p : H} {y z : Pattern rank H}
    (grow : ∃ θ, θ p = next s.g (z.eval θ))
    (meet : ∃ θ, y.eval θ = z.eval θ)
    (pin : ∀ θ, y.eval θ = z.eval θ → θ p = s.base) : occurs p y := by
  classical
  obtain ⟨θ,fix⟩ := grow
  have outside : ¬occurs p z := by
    intro hit
    have le := occurs_size hit θ
    rw [fix] at le
    exact Nat.not_le_of_lt (grows _ _) le
  obtain ⟨φ,common⟩ := meet
  apply Classical.byContradiction
  intro miss
  let ψ := fun q => if q = p then s.tip else φ q
  have stable (t : Pattern rank H) (no : ¬occurs p t) : t.eval ψ = t.eval φ :=
    t.congr_eval (fun q hit => if_neg (show q ≠ p from fun eq => no (eq ▸ hit)))
  have bad := pin ψ ((stable y miss).trans (common.trans (stable z outside).symm))
  exact s.distinct (by simpa [ψ] using bad.symm)

theorem ends_iff (mono : ∀ t, rank t ≤ 1) (p : H) (y : Pattern rank H) :
    (∃ z : Pattern rank H, (∃ θ, θ p = next s.g (z.eval θ)) ∧
       (∃ θ, y.eval θ = z.eval θ) ∧ (∀ θ, y.eval θ = z.eval θ → θ p = s.base)) ↔
    ∃ w, y = spell w (.hole p) := by
  constructor
  · rintro ⟨z,grow,meet,pin⟩
    exact chain mono (s.forced grow meet pin)
  · rintro ⟨w,rfl⟩
    refine ⟨lift (applyWord w s.base),⟨fun _ => next s.g (applyWord w s.base),?_⟩,
      ⟨fun _ => s.base,?_⟩,fun θ h => ?_⟩
    · simp
    · simp [Pattern.eval]
    · simp only [eval_spell,Pattern.eval,eval_lift] at h
      exact left_cancel w h

end Signature
end JCA.Words
