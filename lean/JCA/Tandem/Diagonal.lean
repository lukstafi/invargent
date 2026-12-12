import JCA.Tandem.Increasing

namespace JCA.Tandem.Series
open Words Pattern
variable {S H : Type} {rank : S → Nat} {n : Nat} {s : Signature rank}
    {P : Place (n+1) → Pattern rank H}
    {p : Fin (n+1) → H} {w : Fin (n+1) → List (Letter rank)}
    {f : Fin (n+1) → Fin (n+1)}

structure Reading (P : Place (n+1) → Pattern rank H) (s : Signature rank)
    (p : Fin (n+1) → H) (w : Fin (n+1) → List (Letter rank))
    (f : Fin (n+1) → Fin (n+1)) : Prop where
  bare : ∀ i, P (h i) = .hole (p i)
  data : ∀ i, P (z i) = lift (applyWord (w i) s.base)
  out : ∀ i, P (y i) = spell (w i) (.hole (p (f i)))

namespace Reading
variable (r : Reading P s p w f) (ex : ∃ g, inst P g ∧ Holds (exampleRow s n) g)
include r ex

theorem driven : Chain s w f ∧ (∀ i j, p i = p j → i = j) := by
  obtain ⟨v,⟨θ,hv⟩,sample⟩ := ex
  obtain ⟨initial,same,step⟩ := (test ..).mp sample
  simp only [hv,r.bare,r.data,r.out,eval_lift,eval_spell,Pattern.eval] at initial same step
  have c : Chain s w f := by
    refine ⟨right_cancel s.base (v := [s.g]) initial,fun i => ?_⟩
    have a := step i
    rw [same,← apply_append] at a
    exact (right_cancel s.base a).symm
  refine ⟨c,fun i j e => c.separate (right_cancel s.base ?_)⟩
  rw [← same,← same,e]

theorem order (mono : Monadic.Mono rank)
    (ok : Answers (D (exampleRow s n)) (C s (n+1)) (inst P)) :
    w = word s n ∧ ∀ i, f i = i := by
  obtain ⟨c,inj⟩ := r.driven ex
  have t : Test s p (P ∘ z) (P ∘ y) := by
    refine ⟨inj,?_,?_,?_,?_⟩
    · simp [r.data]
    · intro i j hit
      have a := (Monadic.in_word _ _ _).mp (show occurs (p i)
        (spell (w j) (.hole (p (f j)))) from by simpa only [Function.comp_apply,r.out] using hit)
      rw [inj i (f j) a]
      exact c.earlier _
    · obtain ⟨g,⟨θ,hg⟩,pre⟩ := (ok false).1
      exact ⟨θ,fun i => by simpa only [hg] using (demand_iff _).mp pre i⟩
    · intro ρ pre i
      let g := fun x => (P x).eval ρ
      have fin := (ok false).2 g ⟨ρ,fun _ => rfl⟩ ((demand_iff g).mpr pre)
      simpa only [g,r.bare,Pattern.eval] using (result_iff s g).mp fin i
  have diag (i) : f i = i := by
    have hit := t.diagonal mono i
    simp only [Function.comp_apply,r.out,Monadic.in_word,occurs] at hit
    exact (inj _ _ hit).symm
  exact ⟨c.determined diag,diag⟩

end Reading
end JCA.Tandem.Series
