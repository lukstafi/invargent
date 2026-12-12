import JCA.RationalCode.Compact.Rigid

namespace JCA.RationalCode.Compact
open RationalReplay
variable {S Q : Type} {r : S → Nat} {l u : Q → T}

theorem Same.flip {x y : T} (h : Same l u x y) : Same u l y x := by
  have swap {a b} (g : Generated l u a b) : Generated u l b a := by
    obtain ⟨R,m,step⟩ := g
    refine ⟨fun s t => R t s,m,fun s t e => ?_⟩
    rcases step _ _ e with ⟨q,i,j⟩ | ⟨f,vs,ws,i,j,next⟩
    · exact Or.inl ⟨q,j,i⟩
    · exact Or.inr ⟨f,ws,vs,j,i,next⟩
  obtain ⟨f,xs,ys,rfl,rfl,next⟩ := h
  exact ⟨f,ys,xs,rfl,rfl,fun i => swap (next i)⟩

namespace Code
variable (c : Code r)

theorem same_node (kl : Keyed l) {f : S} {a : Fin (r f) → T} {y}
    (h : Same l u (c.node tree f a) y) :
    ∃ b, y = c.node tree f b ∧ ∀ i, Generated l u (a i) (b i) := by
  obtain ⟨z,t,rfl,hz,ht⟩ := split_pair h
  obtain ⟨b,rfl,next⟩ := fixed_stack kl ht
  exact ⟨b,by rw [fixed_key kl hz]; rfl,next⟩

/-- Along a common constructor step either both wrappers are valid
    and carry the same source constructor, or both are malformed. -/
theorem decode_generated (kl : Keyed l) (ku : Keyed u) {x y : T}
    (g : Generated l u x y) :
    Generated (c.decode ∘ l) (c.decode ∘ u) (c.decode x) (c.decode y) := by
  let R := fun a b => a = b ∨ ∃ v w, Generated l u v w ∧ a = c.decode v ∧ b = c.decode w
  have equal (a b : Rational.Tree r) (e : a = b) : ∃ f xs ys,
      a = Rational.Tree.node f xs ∧ b = Rational.Tree.node f ys ∧
      ∀ i, R (xs i) (ys i) := by
    subst b
    obtain ⟨f,vs,rfl⟩ := Rational.Tree.cases a
    exact ⟨f,vs,vs,rfl,rfl,fun _ => Or.inl rfl⟩
  refine ⟨R,Or.inr ⟨_,_,g,rfl,rfl⟩,?_⟩
  rintro a b (e|⟨v,w,h,rfl,rfl⟩)
  · exact Or.inr (equal a b e)
  have alt : (∃ q, v = l q ∧ w = u q) ∨ Same l u v w := h.cases
  rcases alt with ⟨q,rfl,rfl⟩ | step
  · exact Or.inl ⟨q,rfl,rfl⟩
  by_cases ok : c.Valid v
  · obtain ⟨⟨f,xs⟩,rfl⟩ := ok
    obtain ⟨ys,rfl,next⟩ := c.same_node kl (f := f) (a := xs) step
    unfold value
    rw [decode_node,decode_node]
    exact Or.inr ⟨f,_,_,rfl,rfl,fun i => Or.inr ⟨_,_,next i,rfl,rfl⟩⟩
  · have malformed : ¬ c.Valid w := by
      rintro ⟨⟨f,ys⟩,rfl⟩
      obtain ⟨xs,e,_⟩ := c.same_node ku (f := f) (a := ys) step.flip
      exact ok ⟨⟨f,xs⟩,e⟩
    exact Or.inr (equal _ _ (c.decode_fallback ok malformed))

end Code
end JCA.RationalCode.Compact
