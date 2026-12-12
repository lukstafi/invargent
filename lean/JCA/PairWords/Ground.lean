import JCA.PairWords.Spare

namespace JCA.PairWords.Test
open Words Pattern Monadic
open Groups (Port Ports)
variable {S H : Type} {rank : S → Nat} {n : Nat}
    {s : Signature rank} {b : Letter rank} {p : Ports n H} {Y : Family n (Pattern rank H)}
    (t : Test s b p Y) (ne : s.g ≠ b) (mono : Mono rank)
include t ne mono

/-- Change the final constant of every parameter except markers of
    grounded groups. Every group without a ground coordinate would
    still pass its equalities and would break one of the pins. -/
theorem grounded (i : Fin n) : Fixed Y i := by
  classical
  obtain ⟨θ,sat⟩ := t.sat
  let keep (x : H) := ∃ a j, x = p a j ∧ Fixed Y a
  let ρ (x) := if keep x then θ x else s.shift (θ x)
  have loose {a : Fin n} (free : ¬ Fixed Y a) (j : Place a) :
      (Y a j).eval ρ = s.shift ((Y a j).eval θ) := by
    have some : ∃ q, occurs q (Y a j) := Classical.byContradiction fun miss =>
      free ⟨j,fun q h => miss ⟨q,h⟩⟩
    obtain ⟨q,hit⟩ := some
    have change : ¬ keep q := by
      rintro ⟨x,k,rfl,hx⟩
      exact free ((t.layout ne mono).1 _ _ _ _ hit ▸ hx)
    obtain ⟨w,e⟩ := chain mono hit
    rw [e,eval_spell,eval_spell,Pattern.eval,Pattern.eval,s.shift_word]
    exact congrArg _ (if_neg change)
  have still (a j) : (Y a j).eval ρ = (Y a none).eval ρ := by
    by_cases h : Fixed Y a
    · have stable (k) : (Y a k).eval ρ = (Y a k).eval θ := by
        apply congr_eval
        intro x hit
        obtain ⟨u,e⟩ := t.only ne mono h hit
        exact if_pos (show keep x from ⟨a,u,e,h⟩)
      rw [stable,stable,sat]
    · rw [loose h,loose h,sat]
  apply Classical.byContradiction
  intro free
  have notKept : ¬keep (p i 0) := by
    rintro ⟨a,j,e,h⟩
    obtain ⟨x,k,hit⟩ := t.seen i 0
    have g := (t.layout ne mono).1 i 0 x k hit
    rw [e] at hit
    have r := (t.layout ne mono).1 a j x k hit
    exact free (r.trans g.symm ▸ h)
  have bad := t.pin ρ still i 0
  rw [show ρ (p i 0) = s.shift (θ (p i 0)) from if_neg notKept,t.pin θ sat,low,
    s.shift_word,Signature.shift_base] at bad
  exact s.distinct (left_cancel _ bad).symm

theorem shape : ∃ w : Fin n → Word rank, ∀ i j,
    Y i j = lift (applyWord (w i) (low s b i)) ∨
    ∃ k, Y i j = spell (w i) (hole (p i k)) := by
  obtain ⟨θ,hθ⟩ := t.sat
  obtain ⟨w,hw⟩ := (t.layout ne mono).2
  refine ⟨w,fun i j => ?_⟩
  have val := hw i j θ hθ
  by_cases free : ∃ x, occurs x (Y i j)
  · obtain ⟨x,hit⟩ := free
    obtain ⟨k,rfl⟩ := t.only ne mono (t.grounded ne mono i) hit
    obtain ⟨u,e⟩ := chain mono hit
    rw [e,eval_spell,Pattern.eval,t.pin θ hθ] at val
    exact .inr ⟨k,by rw [e,right_cancel _ val]⟩
  · left
    apply Pattern.separate (Tandem.alphabet s)
    intro ρ
    rw [congr_eval (θ := ρ) (φ := θ) _ (fun x h => (free ⟨x,h⟩).elim),eval_lift,val]

end JCA.PairWords.Test
