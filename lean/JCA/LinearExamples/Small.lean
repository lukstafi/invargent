import JCA.LinearExamples.Share

namespace JCA.LinearExamples
open Pattern Certificate
variable {S B : Type} {rank : S → Nat} {n m r : Nat}
    {D C : Constraint rank (Fin n)} {U : Fin n → Prop}
    {es : Samples rank (Fin n) B} {P : Tuple rank n m} {η : Inputs rank m}

def bound (n w v r : Nat) :=
  let m := n + v
  rebuildBound m (inspectionsBound m (retained w v) (height m w v r)) r

/-- Round 36. Premise and conclusion may share their terms. Each
    example is counted as written, including every occurrence of a blank. -/
theorem certificate (A : Alphabet rank) (arity : ∀ g, rank g ≤ r)
    (U : Fin n → Prop) (W : Written D C) (nd : Independent (names n) es) :
    Prefix U D C es ↔
      ∃ P : Tuple rank n (width n es), Fresh U P ∧ Checks D C P ∧ Covers es (inst P) ∧
        Shared P (bound n W.nodes.length (volume (names n) es) r) := by
  constructor
  · intro yes
    obtain ⟨P,ok⟩ := finite_names A U D C nd yes
    obtain ⟨η,s⟩ := (solution_iff A).mpr ok
    obtain ⟨Q,θ,t,shallow⟩ := shorten A arity W nd s
    obtain ⟨R,ρ,v,small⟩ := share A W nd (Nat.le_add_right _ _) t shallow arity
    exact ⟨R,v.fresh,(check_iff A).mp ⟨⟨ρ,v.active⟩,v.relevance⟩,v.covers,small⟩
  · rintro ⟨P,fr,ok,cov,_⟩
    exact (prefix_iff A U D C es).mpr ⟨_,P,fr,fun _ => (checks_iff A D C P).mp ok,cov⟩

theorem plain_certificate (A : Alphabet rank) (arity : ∀ g, rank g ≤ r)
    (W : Written D C) (nd : Independent (names n) es) :
    Plain D C es ↔
      ∃ P : Tuple rank n (width n es), Checks D C P ∧ Covers es (inst P) ∧
        Shared P (bound n W.nodes.length (volume (names n) es) r) := by
  rw [plain_iff A,certificate A arity _ W nd]
  exact exists_congr fun P => ⟨fun h => h.2,fun h => ⟨fun _ f => f.elim,h⟩⟩

end JCA.LinearExamples
