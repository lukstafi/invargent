import JCA.Branching.Three

namespace JCA.Branching.Obstruction
open Pattern

variable {S : Type} {r : S → Nat}

def apply₂ (p : Context r) (l t : Tree r) := p.eval fun i => if i = lo then l else t

/-- A parameter is named by its two intended values. Under the first
    assignment the three terms must all evaluate to u. Under the second,
    the terms have values p(A,B), p(B,A) and p(A,A). -/
structure Mix (a A B u : Tree r) (p : Context r) where
  left : Pattern r (Tree r × Tree r)
  right : Pattern r (Tree r × Tree r)
  merged : Pattern r (Tree r × Tree r)
  extra : Tree r
  initialL : left.eval Prod.fst = u
  initialR : right.eval Prod.fst = u
  nextL : left.eval Prod.snd = apply₂ p A B
  nextR : right.eval Prod.snd = apply₂ p B A
  nextM : merged.eval Prod.snd = fill A p
  force : ∀ θ, left.eval θ = u → right.eval θ = u →
    (Both p → θ (a,extra) = a) → merged.eval θ = u

namespace Mix

variable (a A B u : Tree r) {p : Context r}

/-- Where one port is absent, p(A,A) is already one of the two other
    values. Copy its whole parameter. -/
theorem inactive (missing : ¬ Both p) : Nonempty (Mix a A B u p) := by
  by_cases hl : occurs lo p
  · have eq : apply₂ p A B = fill A p := by
      apply congr_eval
      intro i occ
      rcases Binary.Signature.two i with l | t
      · subst i; rfl
      · subst i; exact (missing ⟨hl,occ⟩).elim
    exact ⟨⟨hole (u,apply₂ p A B),hole (u,apply₂ p B A),hole (u,apply₂ p A B),
      a,rfl,rfl,rfl,rfl,eq,fun _ l _ _ => l⟩⟩
  · have eq : apply₂ p B A = fill A p := by
      apply congr_eval
      intro i occ
      rcases Binary.Signature.two i with l | t
      · subst i; exact (hl occ).elim
      · subst i; rfl
    exact ⟨⟨hole (u,apply₂ p A B),hole (u,apply₂ p B A),hole (u,apply₂ p B A),
      a,rfl,rfl,rfl,rfl,eq,fun _ _ t _ => t⟩⟩

theorem at_atom (active : Both p) : Nonempty (Mix a A B a p) :=
  ⟨⟨hole (a,apply₂ p A B),hole (a,apply₂ p B A),hole (a,fill A p),
    fill A p,rfl,rfl,rfl,rfl,rfl,fun _ _ _ h => h active⟩⟩

/-- At most one child needs the additional parameter. Therefore the
    same one parameter will work throughout the construction. -/
theorem combine {g : S} (ts : Fin (r g) → Tree r) (ps : Fin (r g) → Context r)
    (no : ¬ Three A (fill A (node g ps)))
    (parts : ∀ i, Mix a A B (ts i) (ps i)) : Nonempty (Mix a A B (.node g ts) (node g ps)) := by
  have existsValue : ∃ w, ∀ i, Both (ps i) → (parts i).extra = w := by
    by_cases active : ∃ i, Both (ps i)
    · obtain ⟨j,yes⟩ := active
      exact ⟨(parts j).extra,fun i h => by rw [both_unique no h yes]⟩
    · exact ⟨a,fun i h => (active ⟨i,h⟩).elim⟩
  obtain ⟨w,hw⟩ := existsValue
  refine ⟨⟨node g (fun i => (parts i).left),node g (fun i => (parts i).right),
    node g (fun i => (parts i).merged),w,
    (node_iff ..).mpr (fun i => (parts i).initialL),
    (node_iff ..).mpr (fun i => (parts i).initialR),
    (node_iff ..).mpr (fun i => (parts i).nextL),
    (node_iff ..).mpr (fun i => (parts i).nextR),
    (node_iff ..).mpr (fun i => (parts i).nextM),?_⟩⟩
  intro θ l t extra
  rw [node_iff] at l t ⊢
  intro i
  apply (parts i).force θ (l i) (t i)
  intro active
  rw [hw i active]
  exact extra ⟨⟨i,active.1⟩,⟨i,active.2⟩⟩

/-- There is only one positive-arity symbol. The root either matches the
    desired first value, or that first value is the unique constant. -/
theorem exists_mix (unique : Sole a) (f : S) (other : ∀ s, s ≠ f → r s = 0)
    (no : ¬ Three A (fill A p)) : Nonempty (Mix a A B u p) := by
  induction p generalizing u with
  | hole i =>
    apply inactive
    intro occ
    have eq : lo = hi := Eq.trans occ.1 (Eq.symm occ.2)
    exact (by decide : lo ≠ hi) eq
  | node s ps ih =>
    by_cases active : Both (node s ps)
    · have same : s = f := by
        apply Classical.byContradiction
        intro ne
        obtain ⟨i,_⟩ := active.1
        have := i.isLt
        have := other s ne
        omega
      subst s
      cases u with
      | node t ts =>
        by_cases eq : t = f
        · subst t
          exact combine a A B ts ps no fun i =>
            Classical.choice (ih i (ts i) (Three.child no i))
        · rw [unique t (other _ eq) ts]
          exact at_atom a A B active
    · exact inactive a A B u active

end Mix
end JCA.Branching.Obstruction
