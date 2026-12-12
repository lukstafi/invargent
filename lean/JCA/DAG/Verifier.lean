import JCA.DAG.Classes

namespace JCA.DAG.Graph
variable {S X I : Type} {rank : S → Nat} [DecidableEq S] [DecidableEq X] [DecidableEq I]
    {G : Graph rank X I} {D C : Edges I}

theorem Proper.realize (p : G.Proper D) (base : Tree rank)
    (ρ : (I → Prop) → Tree rank) : ∃ η, G.Model D η (fun i => (p.form i).eval ρ) := by
  classical
  let η := fun x => if h : ∃ i, G.read i = .input x then
      (p.form h.choose).eval ρ else base
  refine ⟨η,?_,?_⟩
  · intro i
    change (p.form i).eval ρ = _
    cases h : G.read i with
    | input x =>
      have occurs : ∃ i, G.read i = .input x := ⟨i,h⟩
      rw [Gate.value,show η x = (p.form occurs.choose).eval ρ from dif_pos occurs,
        p.same (same_input h occurs.choose_spec)]
    | node f a =>
      rw [p.constructor h]
      rfl
  · rintro ⟨i,j⟩ m
    exact congrArg (Pattern.eval ρ) (p.same (G.premise m))

theorem proper_iff (G : Graph rank X I) (base : Tree rank) (D : Edges I) :
    G.Proper D ↔ G.Consistent D := by
  constructor
  · intro p
    obtain ⟨η,m⟩ := p.realize base (fun _ => base)
    exact ⟨η,_,m⟩
  · rintro ⟨_,_,m⟩; exact m.proper

/-- Equality of the normal forms follows from ground separation in the
    nontrivial signature. No calls to a tree unifier enter the verifier. -/
theorem Proper.entails (p : G.Proper D) (A : Alphabet rank) (C : Edges I) :
    G.Entails D C ↔ ∀ e ∈ C, G.Known D e.1 e.2 := by
  constructor
  · intro h e m
    apply p.injective
    apply Pattern.separate A
    intro ρ
    obtain ⟨η,model⟩ := p.realize A.base ρ
    exact h _ _ model e m
  · exact fun all _ _ model e m => model.forces (all e m)

/-- Deterministic graph check with no strategy search. One saturation
    suffices for all the conclusion edges. -/
def verify (G : Graph rank X I) (D C : Edges I) : Bool :=
  let pairs := G.table D
  G.legal pairs && C.all (fun e => has pairs e.1 e.2)

theorem verify_iff (G : Graph rank X I) (A : Alphabet rank) (D C : Edges I) :
    G.verify D C ↔ G.Consistent D ∧ G.Entails D C := by
  simp only [verify,Bool.and_eq_true,legal_iff,List.all_eq_true,has_iff,← G.proper_iff A.base]
  exact and_congr_right fun p => (p.entails A C).symm

end JCA.DAG.Graph
