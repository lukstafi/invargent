import JCA.RationalReplay.Represent

namespace JCA.RationalReplay
variable {S Q X I : Type} {rank : S → Nat} {qs : List Q}
  {p l r : Q → Pin rank X} {C D : Constraint rank (Q ⊕ X)}
  {P : Rational.Presentation rank (Q ⊕ X) Q I}

/-- Fixing the slots by a row leaves exactly one possible observation.
    The argument allows cycles both in the answer and through the pins. -/
theorem graph_row (allQ : ∀ q, q ∈ qs) (roots : ∀ q, P.nodes (P.root (.inl q)) = .inl q)
    {v : X → Rational.Tree rank} (row : Row p C v)
    (witness : ∃ z, Rational.Step P (ports p v) z ∧ read P z = v) :
    Satisfies (premise qs p) C (Rational.Inst P) := by
  obtain ⟨z,h,rfl⟩ := witness
  refine ⟨⟨Sum.elim (ports p (read P z)) (read P z),⟨_,_,h,?_⟩,
    (holds_premise allQ p _ _).mpr rfl⟩,?_⟩
  · rintro (q | x)
    · rw [h,roots]
      rfl
    · rfl
  rintro g ⟨ρ,w,step,eq⟩ prem
  have hp := pinned allQ prem
  have hw : g ∘ Sum.inr = read P w := funext fun x => eq (.inr x)
  rw [hw] at hp
  have hρ : ρ = g ∘ Sum.inl := by
    funext q
    exact ((eq (.inl q)).trans (by rw [step,roots])).symm
  rw [hρ,hp] at step
  rw [decompose g,hp,hw,feedback_unique P p step h]
  exact row

/-- Coinductive generation suffices for equational definability over
    rational trees. Descendant finiteness yields the required finite graph. -/
theorem converse_generated (qs : List Q) (xs : List X)
    (allQ : ∀ q, q ∈ qs) (allX : ∀ x, x ∈ xs) {v w : X → Rational.Tree rank}
    (left : Row l C v) (right : Row r D w)
    (gen : ∀ x, Generated (ports l v) (ports r w) (v x) (w x)) :
    Answer qs l r C D := by
  obtain ⟨I,P,roots,h,h'⟩ := represent_generated allQ allX gen
  obtain ⟨E,eq⟩ := Rational.equations_of_present (roster qs xs) (cover allQ allX) P
  refine ⟨_,E,?_⟩
  rw [show Rational.projects E = Rational.Inst P from funext fun t => propext (eq t)]
  exact ⟨graph_row allQ roots left h,graph_row allQ roots right h'⟩

theorem answer_iff (a : S) (nullary : rank a = 0) (qs : List Q) (xs : List X)
    (allQ : ∀ q, q ∈ qs) (allX : ∀ x, x ∈ xs)
    (different : ∀ q, (l q).head ≠ (r q).head)
    (separate : ∀ v w i j, ports l v i = ports l v j → ports r w i = ports r w j → i = j) :
    Answer qs l r C D ↔
    ∃ v w, Row l C v ∧ Row r D w ∧ ∀ x, Generated (ports l v) (ports r w) (v x) (w x) := by
  constructor
  · exact forward a nullary qs xs allQ allX different separate
  · rintro ⟨v,w,h,k,g⟩
    exact converse_generated qs xs allQ allX h k g

end JCA.RationalReplay
