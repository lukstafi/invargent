import JCA.RationalTrees.Clock
import JCA.RationalTrees.Payload

namespace JCA.RationalTrees
variable {X : Type} {m n : Monitor X} {b c : Bool} {i j k : Idx}
    {x y z w : T X} {tr : Monitor X → Trace X}

theorem tag_inj (h : tag m b i = tag n c j) : m = n ∧ b = c ∧ i = j :=
  Letter.tag.inj (Option.some.inj (headEq h))

private theorem old_head (a : HasAtom x) :
    x.val [] = some .atom ∨ x.val [] = some .fork := by
  cases a with
  | atom => exact .inl rfl
  | _ => exact .inr rfl

theorem tag_step (rel : Related tr (tag m b i) x) :
    x = tag m b i ∨ ∃ j, next b i j ∧ x = tag m (!b) j := by
  rcases rel.nullary rfl with slot | same
  · rcases slot with old | ⟨n,p,forward|back⟩
    · rcases old_head old.1 with e|e <;> cases e
    · obtain ⟨e,rfl⟩ := Prod.mk.inj forward
      cases p with
      | tag a j adj =>
        obtain ⟨rfl,rfl,rfl⟩ := tag_inj e
        exact .inr ⟨j,adj,rfl⟩
      | _ => cases headEq e
    · obtain ⟨rfl,e⟩ := Prod.mk.inj back
      cases p with
      | tag a j adj =>
        obtain ⟨rfl,rfl,rfl⟩ := tag_inj e
        exact .inr ⟨a,adj,rfl⟩
      | clock => simp only [localPair] at e; split at e <;> cases headEq e
      | _ => cases headEq e
  · exact .inl same

theorem tag_pair (ne : i ≠ k)
    (common : ∀ a, next b i a → next b k a → a = j)
    (left : Related tr (tag m b i) x) (right : Related tr (tag m b k) x) :
    x = tag m (!b) j := by
  rcases tag_step left with rfl | ⟨a,l,rfl⟩ <;>
    rcases tag_step right with eq | ⟨v,t,eq⟩
  · exact (ne (tag_inj eq).2.2).elim
  · exact ((Bool.eq_not_self _).mp (tag_inj eq).2.1).elim
  · exact ((Bool.not_eq_self _).mp (tag_inj eq).2.1).elim
  · have same := (tag_inj eq).2.2
    subst v
    rw [common a l t]

/-- A whole cell can be matched by a port only at the designated
    intermediate endpoint. Its tag identifies the monitor and index. -/
theorem stop_only (slot : Matched tr (cons (tag m b i) x y z) w) :
    b = true ∧ w = nil ∧ y = (tr m).exit i := by
  rcases slot with old | ⟨n,p,forward|back⟩
  · rcases old_head old.1 with e|e <;> cases e
  · obtain ⟨e,_⟩ := Prod.mk.inj forward
    cases p <;> cases headEq e
  · obtain ⟨rfl,e⟩ := Prod.mk.inj back
    cases p with
    | stop j =>
      obtain ⟨labels,_,exit,_⟩ := cons_inj e
      obtain ⟨rfl,rfl,rfl⟩ := tag_inj labels
      exact ⟨rfl,rfl,exit⟩
    | clock => simp only [localPair] at e; split at e <;> cases headEq e
    | _ => cases headEq e

theorem cons_step (rel : Related tr (cons (tag m b i) x y z) w) :
    (b = true ∧ w = nil ∧ y = (tr m).exit i) ∨
    ∃ a d e f, w = cons a d e f ∧ Related tr (tag m b i) a ∧
      Related tr x d ∧ Related tr y e ∧ Related tr z f := by
  rcases rel.node with slot | ⟨ys,rfl,h⟩
  · exact .inl (stop_only slot)
  · exact .inr ⟨_,_,_,_,cons_eta ys,h ⟨0,by simp [arity]⟩,h ⟨1,by simp [arity]⟩,
      h ⟨2,by simp [arity]⟩,h ⟨3,by simp [arity]⟩⟩

end JCA.RationalTrees
