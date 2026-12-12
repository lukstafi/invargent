import JCA.Maximal.Forced
import JCA.Maximal.Three

namespace JCA.Maximal.Example.Forced
open Pattern
variable {H : Type} {Q : Triple H}

theorem forms (ok : Uniform.Accepted U D C (inst Q)) :
    (∃ u, Q 1 = pair (Q 2) u) ∨ Q 1 = pair (Q 0) (Q 2) := by
  classical
  have adm := Uniform.ordinary ok
  obtain ⟨t,u,hy⟩ := shape adm
  have force (i θ) (h : On Q i θ) :
      t.eval θ = c i ∧ u.eval θ = (Q 0).eval θ := by
    unfold On at h
    rw [hy,eval_pair] at h
    exact inject h
  obtain ⟨casesT,xt⟩ := represented (t := t) ok (fun p e => by
    rw [hy,e,occurs_pair]; exact .inl rfl) (fun i θ h => (force i θ h).1)
  rcases casesT with x | z
  · subst t
    have casesU := (represented (t := u) ok (fun p e => by
      rw [hy,e,occurs_pair]; exact .inr rfl)
      (fun i θ h => (force i θ h).2.trans (force i θ h).1)).1
    rcases casesU with x | z
    · subst u
      obtain ⟨x,hx⟩ := xt
      obtain ⟨z,hz⟩ := varies adm (relevant adm)
      have test (ne : x ≠ z) : False := by
        let θ := update (fun _ => b) x a
        have on : On Q false θ := by
          unfold On θ
          rw [hy,hx,eval_pair,eval,update_self]
          rfl
        have bad := relevant adm _ _ on
        rw [hz,eval,show θ z = b from update_other _ _ ne.symm] at bad
        exact neq bad.symm
      right
      rw [hy,hx,hz,Classical.byContradiction test]
    · exact .inr (by rw [hy,z])
  · exact .inl ⟨u,by rw [hy,z]⟩

theorem covered {R : Public rank 3} (ok : Uniform.Accepted U D C R) :
    Above (inst first) R ∨ Above (inst second) R := by
  obtain ⟨_,Q,rfl⟩ := (Uniform.ordinary ok).pattern alphabet
  rcases forms ok with ⟨u,h⟩ | h
  · left
    refine (match_iff alphabet ..).mpr ⟨fun k => if k = 0 then Q 0 else
      if k = 1 then Q 2 else u,?_⟩
    intro i
    have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases3 with rfl | rfl | rfl
    · rfl
    · change (pair (hole 1) (hole 2)).sub _ = _
      rw [sub_pair,h]; rfl
    · rfl
  · right
    refine (match_iff alphabet ..).mpr ⟨fun k => if k = 0 then Q 0 else Q 2,?_⟩
    intro i
    have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases3 with rfl | rfl | rfl
    · rfl
    · change (pair (hole 0) (hole 1)).sub _ = _
      rw [sub_pair,h]; rfl
    · rfl

theorem first_ok : Uniform.Accepted U D C (inst first) :=
  (Uniform.accepts_iff U rows D C alphabet all _).mp (by decide)

theorem second_ok : Uniform.Accepted U D C (inst second) :=
  (Uniform.accepts_iff U rows D C alphabet all _).mp (by decide)

/-- Even changing the presentation of the third answer cannot make
    both premises activate for every choice of its private inputs. -/
theorem third_rejected : ¬ Uniform.Accepted U D C (inst third) := by
  rw [← Uniform.accepts_iff U rows D C alphabet all]
  decide

/-- Exactly two maxima survive the strengthened consistency condition.
    The comparison quantifies over every successful presentation. -/
theorem exactly_two (R : Public rank 3) :
    Uniform.IsMax U D C R ↔ R = inst first ∨ R = inst second := by
  constructor
  · intro top
    rcases covered top.1 with h | h
    · exact .inl (h.eq (top.2 _ first_ok h)).symm
    · exact .inr (h.eq (top.2 _ second_ok h)).symm
  · rintro (rfl|rfl)
    · exact Uniform.of_maximal first_ok ((three _).mpr (.inl rfl)).1
    · exact Uniform.of_maximal second_ok ((three _).mpr (.inr (.inl rfl))).1

theorem incomparable : Incomparable (inst first) (inst second) := by
  rw [Incomparable,← covers_iff alphabet a,← covers_iff alphabet a]
  decide

end JCA.Maximal.Example.Forced
