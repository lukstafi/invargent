import JCA.Chains.Isolation

namespace JCA.Chains
variable {I C X : Type}

/-- Recolour every constant, preserving all other constructors,
    including tuple cells and the terminator. -/
def repaint (first : I) : Closed I C → Closed I C
  | .hole e => nomatch e
  | .node (.atom _ c) _ => atom first c
  | .node .nil xs => .node .nil (fun j => repaint first (xs j))
  | .node .fork xs => .node .fork (fun j => repaint first (xs j))
  | .node .cell xs => .node .cell (fun j => repaint first (xs j))

/-- A query for a particular colour (some i) or for any occurrence
    of tuple syntax (none). -/
def contains (m : Option I) : Closed I C → Prop
  | .hole e => nomatch e
  | .node (.atom i _) _ => m = some i
  | .node .nil _ => m = none
  | .node .fork xs => ∃ j, contains m (xs j)
  | .node .cell xs => m = none ∨ ∃ j, contains m (xs j)

theorem contains_fork (m : Option I) (l r : Closed I C) :
    contains m (fork l r) ↔ contains m l ∨ contains m r := by
  constructor
  · rintro ⟨i,h⟩
    change contains m (if i.val = 0 then l else r) at h
    split at h
    · exact .inl h
    · exact .inr h
  · rintro (hl|hr)
    · exact ⟨⟨0,by simp [arity]⟩,hl⟩
    · exact ⟨⟨1,by simp [arity]⟩,hr⟩

theorem contains_copy (m : Option I) (i : I) (t : Data C) :
    contains m (copy i t) ↔ m = some i := by
  induction t with
  | leaf => rfl
  | fork l r ih jh => rw [copy,contains_fork,ih,jh,or_self]

namespace System
variable [DecidableEq I] [DecidableEq C] {R : System I C X} {first : I}
    {s t : Closed I C}

theorem recolour (R : System I C X) (first : I) (t : Closed I C) :
    R.Conv first .synchronize t (repaint first t) := by
  induction t with
  | hole e => exact e.elim
  | node a xs ih =>
    cases a with
    | atom i c =>
      have eq : Pattern.node (.atom i c) xs = atom i c := by
        unfold atom
        congr 1; funext j; exact nomatch j
      rw [repaint,eq]
      exact R.use_rule first (r := .forget i c) trivial rfl
    | nil | fork | cell =>
      rw [repaint]
      exact .node _ ih

theorem synchronize_iff :
    R.Conv first .synchronize s t ↔ repaint first s = repaint first t := by
  constructor
  · intro h
    refine induction_conv (fun a b => repaint first a = repaint first b)
      (fun _ => rfl) Eq.symm Eq.trans ?_ ?_ h
    · intro r _ active
      cases r with
      | forget => rfl
      | _ => contradiction
    · intro g xs ys _ ih
      cases g with
      | atom => rfl
      | nil | fork | cell =>
        rw [repaint,repaint]
        exact congrArg _ (funext ih)
  · intro eq
    have left := R.recolour first s
    rw [eq] at left
    exact .trans left (.symm (R.recolour first t))

/-- In E ∪ D both the leaf-colour set and the occurrence of tuple
    symbols are invariant under all conversions. -/
theorem preserves (m : Option I) (h : R.Conv first .colour s t) :
    contains m s ↔ contains m t := by
  refine induction_conv (fun a b => contains m a ↔ contains m b)
    (fun _ => Iff.rfl) Iff.symm Iff.trans ?_ ?_ h
  · intro r _ active
    cases r with
    | use => simp only [Rule.left,Rule.right,contains_copy]
    | drop => rfl
    | squash => rw [Rule.left,Rule.right,contains_fork,or_self]
    | forget => contradiction
  · intro g xs ys _ ih
    cases g with
    | atom | nil => rfl
    | fork => exact exists_congr ih
    | cell => exact or_congr Iff.rfl (exists_congr ih)

end System
end JCA.Chains
