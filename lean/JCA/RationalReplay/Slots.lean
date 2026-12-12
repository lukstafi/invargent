import JCA.RationalReplay.Feedback

namespace JCA.RationalReplay
variable {S Q X H I : Type} {rank : S → Nat}
  {P : Rational.Presentation rank (Q ⊕ X) H I}
  {qs : List Q} {l r : Q → Pin rank X} {C D : Constraint rank (Q ⊕ X)}

/-- Changing the head of a coordinate forces the corresponding root to
    read a bare parameter. Distinct pairs cannot read the same parameter. -/
theorem slots (allQ : ∀ q, q ∈ qs)
    (different : ∀ q, (l q).head ≠ (r q).head)
    (separate : ∀ v w i j, ports l v i = ports l v j → ports r w i = ports r w j → i = j)
    (left : Satisfies (premise qs l) C (Rational.Inst P))
    (right : Satisfies (premise qs r) D (Rational.Inst P)) :
    ∃ slot : Q → H, (∀ q, P.nodes (P.root (.inl q)) = .inl (slot q)) ∧
      ∀ i j, slot i = slot j → i = j := by
  obtain ⟨a,z,hz,h⟩ := activated allQ left
  obtain ⟨b,z',hz',h'⟩ := activated allQ right
  have leaf (q : Q) : ∃ u, P.nodes (P.root (.inl q)) = .inl u := by
    cases e : P.nodes (P.root (.inl q)) with
    | inl u => exact ⟨_,rfl⟩
    | inr d =>
      obtain ⟨f,args⟩ := d
      have t := h q
      have t' := h' q
      rw [hz,e] at t
      rw [hz',e] at t'
      exact False.elim (different q
        ((Rational.Tree.node.inj t).1.symm.trans (Rational.Tree.node.inj t').1))
  obtain ⟨slot,s⟩ := Classical.skolem.mp leaf
  refine ⟨slot,s,fun i j he => separate (read P z) (read P z') i j ?_ ?_⟩
  · rw [← h i,← h j,hz (P.root (.inl i)),hz (P.root (.inl j)),s,s,he]
  · rw [← h' i,← h' j,hz' (P.root (.inl i)),hz' (P.root (.inl j)),s,s,he]

theorem pick_slots {slot : Q → H} (distinct : ∀ i j, slot i = slot j → i = j) :
    ∃ pick : H → Option Q, ∀ q, pick (slot q) = some q := by
  classical
  refine ⟨fun h => if e : ∃ q, slot q = h then some e.choose else none,fun q => ?_⟩
  have e : ∃ i, slot i = slot q := ⟨q,rfl⟩
  simp only [dif_pos e,distinct _ _ e.choose_spec]

/-- All unused parameters read the same constant on both rows. -/
def freeze (a : S) (nullary : rank a = 0) (pick : H → Option Q) (p : Q → Pin rank X)
    (h : H) : Pin rank X :=
  match pick h with
  | some q => p q
  | none => ⟨a,fun i => nomatch (nullary ▸ i : Fin 0)⟩

theorem freeze_linked {slot : Q → H} {pick : H → Option Q}
    (roots : ∀ q, P.nodes (P.root (.inl q)) = .inl (slot q))
    (inv : ∀ q, pick (slot q) = some q) (a : S) (nullary : rank a = 0)
    (p : Q → Pin rank X) (q : Q) :
    ∃ h, P.nodes (P.root (.inl q)) = .inl h ∧ freeze a nullary pick p h = p q := by
  exact ⟨_,roots q,by simp only [freeze,inv]⟩

end JCA.RationalReplay
