import JCA.Tandem.Force

namespace JCA.Tandem
open Words Pattern
variable {S H : Type} {rank : S → Nat} {n : Nat}

theorem extend {p : Fin n → H} (inj : ∀ i j, p i = p j → i = j)
    (v : Fin n → Tree rank) (θ : H → Tree rank) :
    ∃ ρ : H → Tree rank, (∀ i, ρ (p i) = v i) ∧ (∀ x, (∀ i, x ≠ p i) → ρ x = θ x) := by
  classical
  let ρ (x : H) := if h : ∃ i, p i = x then v h.choose else θ x
  refine ⟨ρ,fun i => ?_,fun x no => ?_⟩
  · have hit : ∃ j, p j = p i := ⟨i,rfl⟩
    simp only [ρ,dif_pos hit,inj _ _ hit.choose_spec]
  · exact dif_neg (fun ⟨i,e⟩ => no i e.symm)

namespace Test
variable {s : Signature rank} {p : Fin n → H} {Z Y : Fin n → Pattern rank H}
    (t : Test s p Z Y) (mono : Monadic.Mono rank)
include t mono

/-- Shift all non-input parameters together. Wherever Z has a variable
    leaf, changing the matching input from a to g(a) restores the
    equation. The conclusion forbids every such change. -/
theorem ground (i : Fin n) (x : H) : ¬ occurs x (Z i) := by
  classical
  intro hit
  obtain ⟨w,word⟩ := t.words mono
  obtain ⟨θ,h⟩ := t.sat
  have fixed := t.pin θ h
  let v (j) := if ∃ q, occurs q (Z j) then s.tip else s.base
  obtain ⟨ρ,inputs,other⟩ := extend t.inj v (s.shift ∘ θ)
  have stable (j) : (Z j).eval ρ = (Z j).eval (s.shift ∘ θ) :=
    congr_eval _ fun y hy => other _ (fun k e => t.early k j (e ▸ hy))
  have holds (j) : (Y j).eval ρ = (Z j).eval ρ := by
    have old := h j
    rw [word,eval_spell,Pattern.eval,fixed] at old
    rw [word,eval_spell,Pattern.eval,inputs,stable]
    unfold v
    split
    · rename_i has
      obtain ⟨q,occ⟩ := has
      obtain ⟨u,e⟩ := chain mono occ
      rw [e,eval_spell,Pattern.eval] at old
      have shift := congrArg s.shift old
      simpa only [e,eval_spell,Pattern.eval,Function.comp_apply,s.shift_word,
        Signature.shift_base] using shift
    · rename_i none
      exact old.trans (congr_eval _ fun q occ => (none ⟨q,occ⟩).elim)
  have bad := t.pin ρ holds i
  rw [inputs,show v i = s.tip from if_pos ⟨x,hit⟩] at bad
  exact s.distinct bad.symm

theorem shape :
    ∃ w : Fin n → List (Letter rank), ∀ i,
      Y i = spell (w i) (.hole (p i)) ∧ Z i = lift (applyWord (w i) s.base) := by
  obtain ⟨w,word⟩ := t.words mono
  obtain ⟨θ,h⟩ := t.sat
  refine ⟨w,fun i => ⟨word i,?_⟩⟩
  apply Pattern.separate ⟨s.base,s.a,s.g.val,s.diff⟩
  intro ρ
  have eq := congr_eval (θ := ρ) (φ := θ) (Z i) fun x hit => (t.ground mono i x hit).elim
  rw [eq,eval_lift,← h,word,eval_spell,Pattern.eval,t.pin θ h]

end Test
end JCA.Tandem
