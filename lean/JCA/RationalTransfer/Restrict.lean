import JCA.RationalTransfer.Finite

namespace JCA.RationalTransfer
open RationalReplay

variable {S T P Q : Type} {r : S → Nat} {rank : T → Nat}
    {emb : S → T} {same : ∀ f, rank (emb f) = r f}
    {l a : P → Rational.Tree rank} {l' a' : Q → Rational.Tree rank}
    {x y : Rational.Tree rank}

/-- A finite observation bounds the depth of a joint derivation.
    A port used in that derivation has two old, finite observations.
    Therefore we may discard every port with a fresh symbol on either side. -/
theorem restrict
    (keep : ∀ p, Finite emb same (l p) → Finite emb same (a p) →
      ∃ q, l p = l' q ∧ a p = a' q)
    (generated : Generated l a x y) (left : Finite emb same x) (right : Finite emb same y) :
    GeneratedF l' a' x y := by
  obtain ⟨t,rfl⟩ := left
  induction t generalizing y with
  | node f args ih =>
    rcases generated.cases with ⟨p,h,rfl⟩ | ⟨g,xs,ys,h,rfl,each⟩
    · obtain ⟨q,b,c⟩ := keep p ⟨_,h.symm⟩ right
      rw [h,b,c]
      exact .slot q
    · rw [embed] at h
      obtain ⟨eq,k⟩ := Rational.Tree.node.inj h
      subst g
      have e := eq_of_heq k
      subst xs
      rw [embed]
      exact .node _ _ _ (fun i => ih (Fin.cast (same f) i) (right.child i) (each i))

theorem restrict_sum {l a : (Q ⊕ P) → Rational.Tree rank}
    (fresh : ∀ p, Finite emb same (l (.inr p)) → ¬ Finite emb same (a (.inr p)))
    (generated : Generated l a x y) (left : Finite emb same x) (right : Finite emb same y) :
    GeneratedF (fun q => l (.inl q)) (fun q => a (.inl q)) x y := by
  apply restrict _ generated left right
  rintro (q|p) h k
  · exact ⟨q,rfl,rfl⟩
  · exact (fresh p h k).elim

end JCA.RationalTransfer
