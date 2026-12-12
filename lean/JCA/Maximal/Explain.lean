import JCA.Maximal.BitSamples

namespace JCA.Maximal
open Pattern

variable {S X Y : Type} {rank : S → Nat} {n : Nat}
  [DecidableEq S] [DecidableEq X] [DecidableEq Y]
  (A : Alphabet rank) (F : Constraint rank (Fin n ⊕ Y)) (E : Constraint rank (Fin n ⊕ X))

/-- Either terms witnessing F on every solution of E, or one public
    row in the projection of E that F cannot realize. -/
def explain : (Y → Pattern rank (Fin n ⊕ X)) ⊕ (Fin n → Tree rank) :=
  match Decision.unify E with
  | none => .inl fun _ => lift A.base
  | some μ =>
    match Decision.unify F with
    | none => .inr (fun i => (public μ i).eval (fun _ => A.base))
    | some ν =>
      match Samples.Bits.counterexample (public μ) A (public ν) with
      | some g => .inr g
      | none => .inl (realize ν (proposed A.base (public ν) (public μ)))

theorem explain_spec :
    match explain A F E with
    | .inl w => Witnesses F E w
    | .inr g => projects E g ∧ ¬ projects F g := by
  unfold explain
  cases e : Decision.unify E with
  | none =>
    intro g b h
    have bad := (Decision.unify_iff A.base E).mpr ⟨_,h⟩
    rw [e] at bad
    contradiction
  | some μ =>
    have mgu := Decision.unify_mgu e
    cases f : Decision.unify F with
    | none =>
      refine ⟨?_,?_⟩
      · rw [projects_mgu mgu]
        exact ⟨fun _ => A.base,fun _ => rfl⟩
      · rintro ⟨b,h⟩
        have bad := (Decision.unify_iff A.base F).mpr ⟨_,h⟩
        rw [f] at bad
        contradiction
    | some ν =>
      have mgu' := Decision.unify_mgu f
      simp only
      cases t : Samples.Bits.counterexample (public μ) A (public ν) with
      | none =>
        have incl := (Samples.Bits.counterexample_iff ..).mp t
        obtain ⟨_,eq⟩ := (match_iff A ..).mp incl
        exact realized mgu mgu' (proposed_ok A.base _ _ eq)
      | some g =>
        have bad := Samples.difference_some A.base (public ν) A
          (Q := public μ) (tests := Samples.Bits.tests (public μ) A)
          (is := Certificate.names (Samples.Bits.length (public μ))) t
        rw [← projects_mgu mgu,← projects_mgu mgu'] at bad
        exact bad

theorem explain_iff :
    (∃ w, explain A F E = .inl w) ↔ Above (projects F) (projects E) := by
  have h := explain_spec A F E
  cases eq : explain A F E with
  | inl w =>
    rw [eq] at h
    exact ⟨fun _ => (witness_iff A).mpr ⟨w,h⟩,fun _ => ⟨w,rfl⟩⟩
  | inr g =>
    rw [eq] at h
    exact ⟨fun ⟨_,e⟩ => by contradiction,fun up => (h.2 (up g h.1)).elim⟩

end JCA.Maximal
