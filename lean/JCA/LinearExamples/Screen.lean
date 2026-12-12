import JCA.LinearExamples.Search

namespace JCA.LinearExamples
open Pattern Certificate
variable {S B : Type} {rank : S → Nat} {n m r : Nat}
    {D C : Constraint rank (Fin n)} {U : Fin n → Prop}
    {es : Samples rank (Fin n) B} {P : Tuple rank n m} {η : Inputs rank m}

variable [DecidableEq S] [DecidableEq B]
    (D C : Constraint rank (Fin n)) (es : Samples rank (Fin n) B)

/-- If an example always activates the premise, at least one
    completion has to satisfy the conclusion. -/
def screen :=
  (Decision.unify (D ++ C)).isSome && es.all fun e =>
    !(Decision.check [] (D.map (Eqn.map e))) || (Decision.unify (C.map (Eqn.map e))).isSome

theorem screen_of (A : Alphabet rank) (yes : Prefix U D C es) : screen D C es = true := by
  obtain ⟨_,_,_,ok,ex⟩ := yes
  rw [screen,Bool.and_eq_true,List.all_eq_true]
  constructor
  · obtain ⟨v,m,d⟩ := (ok ()).1
    exact (Decision.unify_iff A.base _).mpr
      ⟨v,fun e h => (List.mem_append.mp h).elim (d e) ((ok ()).2 v m d e)⟩
  · intro e mem
    rw [Bool.or_eq_true]
    by_cases hit : Decision.check [] (D.map (Eqn.map e)) = true
    · obtain ⟨v,inR,ρ,eq⟩ := ex e mem
      have d := ((Decision.check_correct A _ _).mp hit).2 ρ (fun _ h => by cases h)
      rw [holds_map,← funext eq] at d
      refine Or.inr ((Decision.unify_iff A.base _).mpr ⟨ρ,?_⟩)
      rw [holds_map,← funext eq]
      exact (ok ()).2 v inR d
    · exact Or.inl (by rw [Bool.eq_false_iff.mpr hit]; rfl)

def arityOf (rank : S → Nat) (letters : List S) := (letters.map rank).foldr max 0

omit [DecidableEq S] in
theorem arity_le (rank : S → Nat) {letters : List S} (all : ∀ s, s ∈ letters) :
    ∀ g, rank g ≤ arityOf rank letters := fun g =>
  le_max (List.mem_map.mpr ⟨g,all _,rfl⟩)

end JCA.LinearExamples
