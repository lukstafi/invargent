import JCA.RationalWire.Pack

namespace JCA.Numbered
open RationalWire RationalReplay
variable {S X Y H : Type} {r : S → Nat}

def move (f : X → Y) (e : Eqn r X) := e.map (Pattern.hole ∘ f)

def relabel (f : X → Y) (P : Plain r X) : Plain r Y where
  D b := move f (P.D b)
  C b := move f (P.C b)

theorem holds (f : X → Y) (e : Eqn r X) (v : Y → Rational.Tree r) :
    Rational.Holds [move f e] v ↔ Rational.Holds [e] (v ∘ f) := by
  exact Rational.holds_map [e] (Pattern.hole ∘ f) v

def lift (f : X → Y) (E : Constraint r (X ⊕ H)) : Constraint r (Y ⊕ H) :=
  E.map (Eqn.map (Pattern.hole ∘ Sum.map f id))

theorem projects (f : X → Y) (E : Constraint r (X ⊕ H)) (v : Y → Rational.Tree r) :
    Rational.projects (lift f E) v ↔ Rational.projects E (v ∘ f) := by
  apply exists_congr
  intro h
  rw [lift,Rational.holds_map]
  have eq :
      (fun x => Rational.eval (Sum.elim v h) ((Pattern.hole ∘ Sum.map f id) x)) =
        Sum.elim (v ∘ f) h := by funext x; cases x <;> rfl
  rw [eq]

theorem relabel_iff (f : X → Y) (g : Y → X) (left : ∀ x, g (f x) = x)
    (right : ∀ y, f (g y) = y) (P : Plain r X) :
    (relabel f P).Yes ↔ P.Yes := by
  have l (v : X → Rational.Tree r) : (v ∘ g) ∘ f = v := funext fun x => congrArg v (left x)
  have k (u : Y → Rational.Tree r) : (u ∘ f) ∘ g = u := funext fun y => congrArg u (right y)
  simp only [Plain.Yes,relabel,Satisfies,holds]
  constructor
  · rintro ⟨B,E,h⟩
    refine ⟨B,lift g E,fun b => ⟨?_,?_⟩⟩
    · obtain ⟨u,a,c⟩ := (h b).1
      exact ⟨u ∘ f,(projects ..).mpr (by rw [k]; exact a),c⟩
    · intro v a c
      have hv := (h b).2 (v ∘ g) ((projects ..).mp a)
      rw [l] at hv
      exact hv c
  · rintro ⟨B,E,h⟩
    refine ⟨B,lift f E,fun b => ⟨?_,?_⟩⟩
    · obtain ⟨v,a,c⟩ := (h b).1
      refine ⟨v ∘ g,?_⟩
      rw [projects,l]
      exact ⟨a,c⟩
    · intro u a c
      exact (h b).2 _ ((projects ..).mp a) c

end JCA.Numbered
