import JCA.Tandem.Positions

namespace JCA.Tandem
open Words Pattern
variable {S H : Type} {rank : S → Nat} {n : Nat}
    (s : Signature rank) (w : Fin n → List (Letter rank))

def model (p : Fin n → H) := layout
  (fun i => lift (applyWord (w i) s.base)) (fun i => hole (p i))
  (fun i => spell (w i) (hole (p i)))

def family : Relation rank (Place n) := fun g =>
  ∀ i, g (z i) = applyWord (w i) s.base ∧ g (y i) = applyWord (w i) (g (h i))

theorem realize {p : Fin n → H} (inj : ∀ i j, p i = p j → i = j) :
    inst (model s w p) = family s w := by
  funext g
  apply propext
  constructor
  · rintro ⟨θ,hg⟩ i
    simp [hg,model,Pattern.eval]
  · intro val
    obtain ⟨ρ,set,_⟩ := extend inj (fun i => g (h i)) (fun _ => s.base)
    refine ⟨ρ,fun j => ?_⟩
    rcases places j with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
      simp [model,Pattern.eval,set,(val i).1,(val i).2]

theorem fresh : Fresh input (model s w id) := by
  intro j hj
  rcases places j with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact (iz i hj).elim
  · refine ⟨i,by simp [model],fun k lt occ => ?_⟩
    rcases places k with ⟨u,rfl⟩ | ⟨u,rfl⟩ | ⟨u,rfl⟩
    · simp [model] at occ
    · simp [model,occurs] at occ
      subst u; omega
    · simp [model,Monadic.in_word,occurs] at occ
      subst u
      simp [h,y] at lt; omega
  · exact (iy i hj).elim

theorem induced {P : Place n → Pattern rank H} {e : Constraint rank (Place n)}
    (legal : Fresh input P) (ok : Answers (D e) (C s n) (inst P)) :
    ∃ p : Fin n → H, (∀ i, P (h i) = .hole (p i)) ∧ Test s p (P ∘ z) (P ∘ y) := by
  have has (i : Fin n) := legal (h i) (ih i)
  let p (i) := (has i).choose
  have mark (i) : P (h i) = hole (p i) := (has i).choose_spec.1
  have avoid (i k) (lt : k < h i) : ¬ occurs (p i) (P k) := (has i).choose_spec.2 k lt
  have mono (i j) (lt : i < j) : p i ≠ p j := by
    intro eq
    apply avoid j (h i) (by simp [h]; omega)
    rw [mark]
    exact Eq.symm eq
  refine ⟨p,mark,⟨fun i j eq => ?_,fun i j => ?_,fun i j hit => ?_,?_,?_⟩⟩
  · rcases Nat.lt_trichotomy i.val j.val with lt|eq'|gt
    · exact (mono i j lt eq).elim
    · exact Fin.ext eq'
    · exact (mono j i gt eq.symm).elim
  · exact avoid i (z j) (by simp [h,z]; omega)
  · exact Nat.le_of_not_lt fun gt => avoid i (y j) (by simp [h,y]; omega) hit
  · obtain ⟨v,⟨θ,eq⟩,pre⟩ := (ok false).1
    exact ⟨θ,fun i => by simpa only [eq,Function.comp_apply] using (demand_iff v).mp pre i⟩
  · intro θ pre i
    let v := fun k => (P k).eval θ
    have fin := (ok false).2 v ⟨θ,fun _ => rfl⟩ ((demand_iff v).mpr pre)
    simpa [v,mark,Pattern.eval] using (result_iff s v).mp fin i

theorem canonical (mono : Monadic.Mono rank) {P : Place n → Pattern rank H}
    {e : Constraint rank (Place n)}
    (legal : Fresh input P) (ok : Answers (D e) (C s n) (inst P)) :
    ∃ w p, (∀ i j, p i = p j → i = j) ∧ P = model s w p := by
  obtain ⟨p,hp,t⟩ := induced s legal ok
  obtain ⟨u,hu⟩ := t.shape mono
  refine ⟨u,p,t.inj,?_⟩
  funext j
  rcases places j with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · simpa only [model,layout_z] using (hu i).2
  · simpa only [model,layout_h] using hp i
  · simpa only [model,layout_y] using (hu i).1

end JCA.Tandem
