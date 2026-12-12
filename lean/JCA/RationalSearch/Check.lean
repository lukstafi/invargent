import JCA.RationalSearch.Reflect

namespace JCA.RationalSearch
variable {S V : Type} {rank : S → Nat}

def sample (D C : Constraint rank V) : Sample rank V where
  written := Rational.Closure.written (D ++ C) []
  closed := Rational.Closure.child (D ++ C) []

theorem includes {D C : Constraint rank V} {e : Eqn rank V} (m : e ∈ D ++ C) :
    e.lhs ∈ (sample D C).written ∧ e.rhs ∈ (sample D C).written :=
  Rational.Closure.sides _ _ m

variable [DecidableEq S]

theorem active_graph {D : Constraint rank V} (C : Constraint rank V)
    {θ : V → Rational.Tree rank} (h : Rational.Holds D θ) (β : (sample D C).State → S) :
    active ((sample D C).graph θ β) ((sample D C).valuation θ) D = true := by
  apply (active_iff ..).mpr
  intro e m
  obtain ⟨ml,mr⟩ := includes (List.mem_append_left C m)
  refine ⟨_,(sample D C).read_code θ β e.lhs ml,?_⟩
  rw [h e m]
  exact (sample D C).read_code θ β e.rhs mr

variable [DecidableEq V] (ss : Cover S) (vs : Cover V)

def models (rank : S → Nat) (n : Nat) : Cover (Graph rank n × (V → Fin n)) where
  items := (graphs rank ss n).items.flatMap fun δ =>
    (tables vs (range n)).items.map fun ζ => (δ,ζ)
  complete := by
    rintro ⟨δ,ζ⟩
    exact List.mem_flatMap.mpr ⟨δ,(graphs _ _ _).complete _,List.mem_map.mpr
      ⟨ζ,(tables _ _).complete _,rfl⟩⟩

def test (D C : Constraint rank V) :=
  let trials := (models ss vs rank (sample D C).width).items
  (trials.any fun t => active t.1 t.2 D) &&
    (trials.all fun t => !(active t.1 t.2 D) || consequence t.1 t.2 C)

theorem test_iff (D C : Constraint rank V) :
    test ss vs D C = true ↔
    (∃ (δ : Graph rank (sample D C).width) (ζ : V → (sample D C).State), active δ ζ D = true) ∧
    (∀ (δ : Graph rank (sample D C).width) (ζ : V → (sample D C).State), active δ ζ D = true →
      consequence δ ζ C = true) := by
  simp only [test,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    (models _ _ _ _).complete,true_and,true_implies,Prod.exists,Prod.forall]
  refine and_congr Iff.rfl ?_
  refine forall_congr' fun δ => forall_congr' fun ζ => ?_
  cases active δ ζ D <;> simp

/-- The finite search checks nonvacuity and entailment together.
    Both use the same number of states, even for a cyclic witness. -/
theorem check (A : Alphabet S) (D C : Constraint rank V) :
    test ss vs D C = true ↔ (∃ θ, Rational.Holds D θ) ∧
      ∀ θ, Rational.Holds D θ → Rational.Holds C θ := by
  rw [test_iff]
  constructor
  · rintro ⟨⟨δ,ζ,activeD⟩,all⟩
    refine ⟨⟨_,active_holds δ ζ activeD⟩,?_⟩
    intro θ h e mem
    obtain ⟨ml,mr⟩ := includes (List.mem_append_right D mem)
    let W := sample D C
    apply W.reflect θ A (W.marked θ ml) (W.marked θ mr)
    intro β
    have ok := all _ _ (active_graph C h β)
    exact (consequence_iff ..).mp ok e mem _ _
      (W.read_code θ β e.lhs ml) (W.read_code θ β e.rhs mr)
  · rintro ⟨⟨θ,sat⟩,entails⟩
    exact ⟨⟨_,_,active_graph C sat (fun _ => A.a)⟩,fun δ ζ h =>
      consequence_of_holds δ ζ (entails _ (active_holds δ ζ h))⟩

end JCA.RationalSearch
