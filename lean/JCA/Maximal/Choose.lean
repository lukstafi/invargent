import JCA.Maximal.Climb

namespace JCA.Maximal.Relax
open Pattern Certificate

variable {S I X : Type} {rank : S → Nat} {n : Nat}
    (U : Fin n → Prop) [DecidablePred U] [DecidableEq S] (rows : List I)
    (D C : I → Constraint rank (Fin n)) (base : Tree rank)
    [DecidableEq X]

def choose (P : Tuple rank n X) : Presentation rank n :=
  Decision.Finite.emit U (one U rows D C base (normalize P))

theorem choose_spec (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    (P : Tuple rank n X) (ok : Admissible U D C (inst P)) :
    let E := choose U rows D C base P
    Valid U E ∧ IsMax U D C (projects E) ∧ Above (projects E) (inst P) := by
  have good : Admissible U D C (inst (normalize P)) := by rw [normalize_spec base]; exact ok
  obtain ⟨top,up⟩ := one_spec U rows D C base A all _ good
  rw [normalize_spec base] at up
  have fresh := ((admissible_iff A _).mp top.1).1
  simp only [choose,Decision.Finite.emit_eq U _ fresh,(presentation_exact U _).eq]
  exact ⟨presentation_valid U _ fresh,top,up⟩

variable (E : Constraint rank (Fin n ⊕ X))

def maximal : Bool :=
  match Decision.unify E with
  | none => false
  | some μ => check U rows D C E && (improve U rows D C base (public μ)).isNone

theorem maximal_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows) :
    maximal U rows D C base E = true ↔ Valid U E ∧ IsMax U D C (projects E) := by
  unfold maximal
  cases e : Decision.unify E with
  | none =>
    refine ⟨fun h => by contradiction,?_⟩
    rintro ⟨v,m⟩
    have h := (check_iff U rows D C E A all).mpr ⟨v,m.1.2⟩
    rw [check,e] at h
    contradiction
  | some μ =>
    have eq := projects_mgu (Decision.unify_mgu e)
    simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,check_iff U rows D C E A all]
    constructor
    · rintro ⟨⟨v,ans⟩,no⟩
      have adm : Admissible U D C (projects E) := ⟨⟨X,E,rfl,v⟩,ans⟩
      rw [eq] at adm ⊢
      exact ⟨v,(stop_iff U rows D C base A all _ adm).mp no⟩
    · rintro ⟨v,m⟩
      refine ⟨⟨v,m.1.2⟩,?_⟩
      rw [eq] at m
      exact (stop_iff U rows D C base A all _ m.1).mpr m

end JCA.Maximal.Relax
