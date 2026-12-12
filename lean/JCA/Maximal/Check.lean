import JCA.Maximal.Private

namespace JCA.Maximal
open Pattern Certificate
variable {S I X : Type} {rank : S → Nat} {n : Nat}
  [DecidableEq S] [DecidableEq X] (U : Fin n → Prop) [DecidablePred U]
  (rows : List I) (D C : I → Constraint rank (Fin n))
  (base : Tree rank) (E : Constraint rank (Fin n ⊕ X))

attribute [local instance] Decision.termEq

instance freeDecision (xs : List X) (μ : Fin n ⊕ X → Pattern rank (Fin n ⊕ X)) :
    Decidable (Free U xs μ) := by unfold Free; infer_instance

/-- Test this very presentation, including its private coordinates. -/
def check : Bool :=
  match Decision.unify E with
  | none => false
  | some μ =>
    accepts U rows D C (public μ) && decide (Free U (privateNames E) μ)

theorem check_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows) :
    check U rows D C E = true ↔ Valid U E ∧ Answers D C (projects E) := by
  unfold check
  cases e : Decision.unify E with
  | none =>
    refine ⟨fun h => by contradiction,?_⟩
    rintro ⟨valid,_⟩
    obtain ⟨_,_,win⟩ := valid (fun _ => A.base)
    have h := (Decision.unify_iff A.base E).mpr ⟨_,win (fun _ => A.base)⟩
    rw [e] at h
    contradiction
  | some μ =>
    have mgu := Decision.unify_mgu e
    simp only [Bool.and_eq_true,accepts_iff U rows D C A all,admissible_iff A,
      decide_eq_true_eq,valid_iff A mgu,projects_mgu mgu]
    exact ⟨fun ⟨⟨p,h⟩,f⟩ => ⟨⟨p,f⟩,h⟩,fun ⟨⟨p,f⟩,h⟩ => ⟨⟨p,h⟩,f⟩⟩

/-- Reject a presentation with an invalid leading game even when a
    different presentation of the same public projection would work. -/
def checked : Option (List (Presentation rank n)) :=
  if check U rows D C E then maximize U rows D C base E else none

theorem checked_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows) :
    (checked U rows D C base E).isSome = true ↔ Valid U E ∧ Answers D C (projects E) := by
  rw [checked,← check_iff U rows D C E A all]
  split
  · rename_i h
    obtain ⟨v,a⟩ := (check_iff U rows D C E A all).mp h
    obtain ⟨result,m,_⟩ := successful U rows D C base E A all v a
    rw [m]
    exact ⟨fun _ => h,fun _ => rfl⟩
  · rename_i h
    exact ⟨fun x => by contradiction,fun x => (h x).elim⟩

theorem checked_spec (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    {result} (yes : checked U rows D C base E = some result) :
    result ≠ [] ∧ Solutions U D C (projects E) result := by
  unfold checked at yes
  split at yes
  · rename_i h
    obtain ⟨v,a⟩ := (check_iff U rows D C E A all).mp h
    obtain ⟨_,m,ok⟩ := successful U rows D C base E A all v a
    rw [yes] at m; cases m
    exact ok
  · contradiction

/-- Recognize maximal answers by asking whether one of the maximal
    extensions is contained in the seed itself. -/
def maximal : Bool :=
  match checked U rows D C base E with
  | none => false
  | some xs => xs.any fun F => (witnesses base E F).isSome

theorem maximal_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows) :
    maximal U rows D C base E = true ↔ Valid U E ∧ IsMax U D C (projects E) := by
  unfold maximal
  cases e : checked U rows D C base E with
  | none =>
    refine ⟨fun h => by contradiction,?_⟩
    rintro ⟨v,m⟩
    have bad := (checked_iff U rows D C base E A all).mpr ⟨v,m.1.2⟩
    rw [e] at bad
    contradiction
  | some result =>
    have good := (checked_iff U rows D C base E A all).mp (by rw [e]; rfl)
    have basis := (checked_spec U rows D C base E A all e).2
    rw [List.any_eq_true]
    constructor
    · rintro ⟨F,m,w⟩
      have same := (witnesses_correct A base _ _).mp w
      rw [same.eq (basis.sound F m).2]
      exact ⟨good.1,basis.maximal m⟩
    · rintro ⟨_,h⟩
      obtain ⟨F,m,same⟩ := (basis.exact_list _).mpr ⟨h,.refl _⟩
      exact ⟨F,m,(witnesses_correct A base _ _).mpr (by rw [same]; exact .refl _)⟩

end JCA.Maximal
