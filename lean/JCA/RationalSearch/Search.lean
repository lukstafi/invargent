import JCA.RationalSearch.Number

namespace JCA.RationalSearch
variable {S X : Type} {rank : S → Nat} {n : Nat} [DecidableEq S] [DecidableEq X]
    (ss : Cover S) (xs : Cover X) (D C : Bool → Constraint rank X)

/-- Test presentations with n states. A successful stage returns
    literal equations over 2n private names, usable as a witness.
    Failure at a single stage carries no global negative conclusion. -/
def stage (n : Nat) : Option (Constraint rank (X ⊕ (Fin n ⊕ Fin n))) :=
  ((trials rank ss xs n).items.map fun t => Rational.Presentation.system xs.items (present t)).find?
    (verify ss xs ((range n).sum (range n)) D C)

theorem stage_sound (A : Alphabet S) {E : Constraint rank (X ⊕ (Fin n ⊕ Fin n))}
    (h : stage ss xs D C n = some E) : Accepts D C E :=
  (verify_iff ss xs _ A D C E).mp (List.find?_some h)

omit [DecidableEq S] [DecidableEq X] in
theorem candidate (h : Answer D C) :
    ∃ (n : Nat) (t : Trial rank X n),
      Accepts D C (Rational.Presentation.system xs.items (present t)) := by
  obtain ⟨B,E,ok⟩ := h
  obtain ⟨v,sat,_⟩ := (ok false).1
  obtain ⟨I,P,eq⟩ := Rational.present_of_sat xs.items xs.complete sat
  obtain ⟨t,e⟩ := numbered P
  refine ⟨_,t,?_⟩
  have same : Rational.projects (Rational.Presentation.system xs.items (present t)) =
      Rational.projects E := by
    funext w
    exact propext ((Rational.Presentation.correct xs.items (present t) xs.complete w).trans
      ((e w).trans (eq w).symm))
  intro b
  rw [same]
  exact ok b

theorem eventually (A : Alphabet S) (h : Answer D C) :
    ∃ n, (stage ss xs D C n).isSome = true := by
  obtain ⟨k,t,yes⟩ := candidate xs D C h
  refine ⟨k,?_⟩
  cases e : stage ss xs D C k with
  | some => rfl
  | none =>
    have no := List.find?_eq_none.mp e
    have accepted := (verify_iff ss xs ((range k).sum (range k)) A D C _).mpr yes
    exact (no _ (List.mem_map.mpr ⟨t,(trials _ _ _ _).complete _,rfl⟩) accepted).elim

/-- A uniform semidecision over finite variable and symbol rosters.
    Search n = 0, 1, ... until a stage succeeds. -/
theorem search_iff (A : Alphabet S) :
    (∃ n, (stage ss xs D C n).isSome = true) ↔ Answer D C := by
  refine ⟨?_,eventually ss xs D C A⟩
  rintro ⟨k,h⟩
  obtain ⟨E,eq⟩ := Option.isSome_iff_exists.mp h
  exact ⟨_,E,stage_sound ss xs D C A eq⟩

end JCA.RationalSearch
