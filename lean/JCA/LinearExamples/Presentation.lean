import JCA.LinearExamples.Small

namespace JCA.LinearExamples
open Pattern Certificate
variable {S B : Type} {rank : S → Nat} {n m r : Nat}
    {D C : Constraint rank (Fin n)} {U : Fin n → Prop}
    {es : Samples rank (Fin n) B} {P : Tuple rank n m} {η : Inputs rank m}

/-- Shared size for the presentation itself. The left sides contribute
    one extra public variable node each. -/
theorem emit_size {k : Nat} (U : Fin n → Prop) (small : Shared P k) :
    ∃ ts, Closed ts ∧ Contains ts (presentation U P) ∧ ts.length ≤ n+k := by
  obtain ⟨ts,cl,all,len⟩ := small
  let public : Fin n → Pattern rank (Fin n ⊕ Fin m) := fun i => hole (.inl i)
  refine ⟨List.ofFn public ++ ts.map (sub (expose U P)),?_,?_,?_⟩
  · intro g args mem i
    rcases List.mem_append.mp mem with l | h
    · obtain ⟨_,eq⟩ := List.mem_ofFn.mp l
      contradiction
    obtain ⟨t,mt,eq⟩ := List.mem_map.mp h
    cases t with
    | hole x => simp only [sub,expose] at eq; split at eq <;> contradiction
    | node s ys =>
      rw [sub] at eq
      cases eq
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,cl mt i,rfl⟩)
  · intro e h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩),
      List.mem_append_right _ (List.mem_map.mpr ⟨_,all i,rfl⟩)⟩
  · simpa only [List.length_append,List.length_ofFn,List.length_map] using
      Nat.add_le_add_left len n

theorem equations_iff (A : Alphabet rank) (arity : ∀ g, rank g ≤ r)
    (U : Fin n → Prop) (W : Written D C) (nd : Independent (names n) es) :
    Prefix U D C es ↔
      ∃ E : Constraint rank (Fin n ⊕ Fin (width n es)),
        Valid U E ∧ Ordinary D C (projects E) ∧ Covers es (projects E) ∧
        E.length = n ∧ ∃ ts, Closed ts ∧ Contains ts E ∧
          ts.length ≤ n + bound n W.nodes.length (volume (names n) es) r := by
  constructor
  · intro ans
    obtain ⟨P,fr,ok,cov,small⟩ := (certificate A arity U W nd).mp ans
    refine ⟨presentation U P,presentation_valid U P fr,?_⟩
    rw [(presentation_exact U P).eq]
    exact ⟨fun _ => (checks_iff A D C P).mp ok,cov,
      by simp [presentation,equations],emit_size U small⟩
  · rintro ⟨E,v,h,c,_⟩
    exact ⟨_,E,v,h,c⟩

end JCA.LinearExamples
