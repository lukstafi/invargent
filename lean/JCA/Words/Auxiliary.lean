import JCA.Words.Marker

namespace JCA.Words.Signature
open Pattern
variable {S H : Type} {rank : S → Nat} (s : Signature rank)

/-- Replacing the final constant by g(a) commutes with applying any
    unary word. -/
def shift : Tree rank → Tree rank
  | .node b args => if rank b = 0 then s.tip else .node b fun i => shift (args i)

@[simp] theorem shift_base : s.shift s.base = s.tip := by simp [base,shift,s.arity]

theorem shift_word (u : List (Letter rank)) (t : Tree rank) :
    s.shift (applyWord u t) = applyWord u (s.shift t) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [applyWord,next,shift,a.property,ih]

/-- Even the private auxiliary z has a forced value. A variable suffix
    would let the witness for y=z survive replacing all terminal
    constants by g(a). That would violate the conclusion h=a. -/
theorem auxiliary (mono : ∀ t, rank t ≤ 1) {p : H} {z : Pattern rank H}
    {w : List (Letter rank)}
    (meet : ∃ θ, applyWord w (θ p) = z.eval θ)
    (pin : ∀ θ, applyWord w (θ p) = z.eval θ → θ p = s.base) :
    z = lift (applyWord w s.base) := by
  obtain ⟨θ,eq⟩ := meet
  have fixed := pin θ eq
  have empty (q) : ¬occurs q z := by
    intro hit
    obtain ⟨v,rfl⟩ := chain mono hit
    have other := congrArg s.shift eq
    simp only [eval_spell,eval,s.shift_word] at other
    have bad := pin (fun x => s.shift (θ x)) (by simpa only [eval_spell,eval] using other)
    exact s.distinct (by simpa [fixed] using bad.symm)
  apply Pattern.separate ⟨s.base,s.a,s.g.val,s.diff⟩
  intro ρ
  rw [congr_eval z (θ := ρ) (φ := θ) (fun x h => (empty x h).elim),← eq,fixed,eval_lift]

end JCA.Words.Signature
