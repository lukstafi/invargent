import JCA.Maximal.Local

namespace JCA.Maximal.Relax
open Pattern Certificate

variable {S I X : Type} {rank : S → Nat} {n : Nat}
    (U : Fin n → Prop) [DecidablePred U] [DecidableEq S] (rows : List I)
    (D C : I → Constraint rank (Fin n)) (base : Tree rank)

def improve [DecidableEq X] (Q : Tuple rank n X) : Option (Candidate rank n) :=
  ((neighbors Q).find? fun R => !covers base Q R && accepts U rows D C R).map normalize

theorem improves [DecidableEq X] (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    {Q : Tuple rank n X} {P} (h : improve U rows D C base Q = some P) :
    Admissible U D C (inst P) ∧ Above (inst P) (inst Q) ∧ ¬ Above (inst Q) (inst P) := by
  obtain ⟨R,e,rfl⟩ := Option.map_eq_some'.mp h
  have test := List.find?_some e
  simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,covers_iff A,
    accepts_iff U rows D C A all] at test
  rw [normalize_spec base]
  exact ⟨test.2,above A (List.mem_of_find?_eq_some e),test.1⟩

/-- Local failure already certifies global maximality. -/
theorem stop_iff [DecidableEq X] (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    (Q : Tuple rank n X) (ok : Admissible U D C (inst Q)) :
    improve U rows D C base Q = none ↔ IsMax U D C (inst Q) := by
  constructor
  · intro no
    refine ⟨ok,?_⟩
    intro T valid hi
    apply Classical.byContradiction
    intro strict
    obtain ⟨_,P,rfl⟩ := valid.pattern A
    obtain ⟨R,m,smaller,ne⟩ := local_step A P Q hi strict
    have middle := between A ok valid (above A m) smaller
    rw [improve,Option.map_eq_none',List.find?_eq_none] at no
    apply no R m
    simp [← Bool.not_eq_true,covers_iff A,accepts_iff U rows D C A all,ne,middle]
  · intro top
    cases h : improve U rows D C base Q with
    | none => rfl
    | some P =>
      obtain ⟨adm,up,strict⟩ := improves U rows D C base A all h
      exact (strict (top.2 _ adm up)).elim

def climb : Nat → Candidate rank n → Candidate rank n
  | 0, Q => Q
  | k+1, Q =>
    match improve U rows D C base Q with
    | none => Q
    | some P => climb k P

theorem climb_spec (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    (k : Nat) (Q : Candidate rank n) (ok : Admissible U D C (inst Q))
    (fuel : Thesis.Tuples.measure (names n) Q ≤ k) :
    let R := climb U rows D C base k Q
    IsMax U D C (inst R) ∧ Above (inst R) (inst Q) := by
  induction k generalizing Q with
  | zero =>
    have no : improve U rows D C base Q = none := by
      cases h : improve U rows D C base Q with
      | none => rfl
      | some P =>
        obtain ⟨_,up,strict⟩ := improves U rows D C base A all h
        have lt := rank_drop A P Q up strict
        exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le lt fuel)).elim
    exact ⟨(stop_iff U rows D C base A all Q ok).mp no,.refl _⟩
  | succ k ih =>
    simp only [climb]
    cases h : improve U rows D C base Q with
    | none => exact ⟨(stop_iff U rows D C base A all Q ok).mp h,.refl _⟩
    | some P =>
      obtain ⟨good,up,strict⟩ := improves U rows D C base A all h
      have lt := rank_drop A P Q up strict
      obtain ⟨top,above⟩ := ih P good (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt fuel))
      exact ⟨top,above.trans up⟩

/-- Find one maximal answer in at most as many successful local moves
    as the starting tuple has nodes. A move may examine many subsets. -/
def one (Q : Candidate rank n) := climb U rows D C base (Thesis.Tuples.nodes (names n) Q) Q

theorem one_spec (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    (Q : Candidate rank n) (ok : Admissible U D C (inst Q)) :
    IsMax U D C (inst (one U rows D C base Q)) ∧
      Above (inst (one U rows D C base Q)) (inst Q) :=
  climb_spec U rows D C base A all _ Q ok (Nat.sub_le ..)

end JCA.Maximal.Relax
