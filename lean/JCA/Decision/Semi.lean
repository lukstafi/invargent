import JCA.Decision.Finite
import JCA.Decision.Common

namespace JCA.Decision
open Pattern Certificate

variable {S I : Type} {rank : S → Nat} {n k : Nat} [DecidableEq S]
  (U : Fin n → Prop) [DecidablePred U] (rows : List I) (letters : List S)
  (D C : I → Constraint rank (Fin n))

def verifyRows (P : Fin n → Term rank k) : Bool :=
  Finite.scope U P && rows.all fun i =>
    check ((D i).map (Eqn.map P)) ((C i).map (Eqn.map P))

theorem verify_rows (all : ∀ i, i ∈ rows) (A : Alphabet rank) (P : Fin n → Term rank k) :
    verifyRows U rows D C P = true ↔ Fresh U P ∧ Answers D C (inst P) := by
  rw [verifyRows,Bool.and_eq_true,Finite.scope_iff,List.all_eq_true]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro ok i
    exact (checks_iff A _ _ _).mp ((check_iff A).mp ((check_correct A _ _).mp (ok i (all i))))
  · intro answer i _
    exact (check_correct A _ _).mpr ((check_iff A).mpr ((checks_iff A _ _ _).mpr (answer i)))

/-- Stage k permits k parameters and patterns of height at most k.
    Row witnesses need not agree. -/
def stage (k : Nat) : Option (Constraint rank (Fin n ⊕ Fin k)) :=
  let candidates := tuples n (fun _ => terms rank letters (names k) k)
  (candidates.find? (verifyRows U rows D C)).map (fun P => Finite.emit U P)

theorem stage_sound (all : ∀ i, i ∈ rows) (A : Alphabet rank)
    {E} (yes : stage U rows letters D C k = some E) :
    Valid U E ∧ Answers D C (projects E) := by
  obtain ⟨P,ok,rfl⟩ := Option.map_eq_some'.mp yes
  obtain ⟨fresh,answers⟩ := (verify_rows U rows D C all A P).mp (List.find?_some ok)
  rw [Finite.emit_eq _ _ fresh,(presentation_exact U P).eq]
  exact ⟨presentation_valid _ _ fresh,answers⟩

theorem stage_iff (all : ∀ i, i ∈ rows) (full : ∀ s, s ∈ letters) (A : Alphabet rank) :
    (stage U rows letters D C k).isSome = true ↔
      ∃ P : Fin n → Term rank k, (∀ i, Within k (P i)) ∧ Fresh U P ∧ Answers D C (inst P) := by
  let pool := tuples n (fun _ => terms rank letters (names k) k)
  have mem (P : Fin n → Term rank k) : P ∈ pool ↔ ∀ i, Within k (P i) := by
    simp [pool,mem_terms full]
  simp only [stage,Option.isSome_map']
  constructor
  · intro h
    obtain ⟨P,e⟩ := Option.isSome_iff_exists.mp h
    exact ⟨P,(mem _).mp (List.mem_of_find?_eq_some e),
      (verify_rows U rows D C all A _).mp (List.find?_some e)⟩
  · rintro ⟨P,tall,ok⟩
    have good := (verify_rows U rows D C all A P).mpr ok
    change (pool.find? (verifyRows U rows D C)).isSome = true
    cases e : pool.find? (verifyRows U rows D C) with
    | none => exact (List.find?_eq_none.mp e P ((mem _).mpr tall) good).elim
    | some => rfl

/-- Recursive enumerability for any finite number of implications. A
    negative stage only rules out patterns up to its two bounds. -/
theorem semi_iff (all : ∀ i, i ∈ rows) (full : ∀ s, s ∈ letters) (A : Alphabet rank) :
    (∃ k, (stage U rows letters D C k).isSome = true) ↔ HasPrefixAnswer U D C := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨E,yes⟩ := Option.isSome_iff_exists.mp h
    exact ⟨Fin k,E,stage_sound U rows letters D C all A yes⟩
  · intro answer
    obtain ⟨_,P,fresh,valid⟩ := (prefix_patterns U A D C).mp answer
    obtain ⟨k,Q,eq,ok,height⟩ := Finite.number U P A fresh
    exact ⟨k,(stage_iff U rows letters D C all full A).mpr ⟨Q,height,ok,eq.symm ▸ valid⟩⟩

end JCA.Decision
