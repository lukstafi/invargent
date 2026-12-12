import JCA.Presentation
import JCA.Thesis.Height

namespace JCA.Maximal
open Pattern
variable {S I X Y : Type} {rank : S → Nat} {n : Nat}

abbrev Public (rank : S → Nat) (n : Nat) := Relation rank (Fin n)
abbrev Tuple (rank : S → Nat) (n : Nat) (X : Type) := Fin n → Pattern rank X

/-- The more general relation comes first. -/
def Above (R T : Public rank n) := ∀ g, T g → R g

theorem Above.refl (R : Public rank n) : Above R R := fun _ h => h

theorem Above.trans {R T V : Public rank n} (rt : Above R T) (tv : Above T V) : Above R V :=
  fun g h => rt g (tv g h)

theorem Above.eq {R T : Public rank n} (rt : Above R T) (tr : Above T R) : R = T :=
  funext fun g => propext ⟨tr g,rt g⟩

theorem match_iff (A : Alphabet rank) (P : Tuple rank n X) (Q : Tuple rank n Y) :
    Above (inst P) (inst Q) ↔ ∃ σ : X → Pattern rank Y, ∀ i, (P i).sub σ = Q i :=
  Thesis.Tuples.matching A

/-- The answer may have any type of auxiliary names. Validity quantifies
    those names universally before the entire prefix. The order between
    answers only observes their public projections. -/
def Admissible (U : Fin n → Prop) (D C : I → Constraint rank (Fin n)) (R : Public rank n) :=
  (∃ (B : Type) (E : Constraint rank (Fin n ⊕ B)), projects E = R ∧ Valid U E) ∧
  Answers D C R

def IsMax (U : Fin n → Prop) (D C : I → Constraint rank (Fin n)) (R : Public rank n) :=
  Admissible U D C R ∧ ∀ T, Admissible U D C T → Above T R → Above R T

variable {U : Fin n → Prop} {D C : I → Constraint rank (Fin n)} {R : Public rank n}

theorem Admissible.pattern (A : Alphabet rank) (ok : Admissible U D C R) :
    ∃ (H : Type) (P : Tuple rank n H), R = inst P := by
  obtain ⟨⟨B,E,rfl,valid⟩,_⟩ := ok
  obtain ⟨play,_,win⟩ := valid (fun _ => A.base)
  have sat : projects E (play (fun _ => A.base)) := ⟨_,win _⟩
  obtain ⟨P,h⟩ := presents_of_sat sat
  exact ⟨_,P,h.eq⟩

theorem admissible_iff (A : Alphabet rank) (P : Tuple rank n X) :
    Admissible U D C (inst P) ↔ Fresh U P ∧ Answers D C (inst P) := by
  have test := presentation_criterion U P A
  constructor
  · rintro ⟨⟨B,E,eq,valid⟩,h⟩
    have pres : Presents E P := fun g => Iff.of_eq (congrFun eq g)
    exact ⟨test.2.mp (test.1.mp ⟨B,E,pres,valid⟩),h⟩
  · rintro ⟨fresh,h⟩
    exact ⟨⟨_,_,(presentation_exact U P).eq,presentation_valid U P fresh⟩,h⟩

/-- A strictly larger public answer has strictly smaller rank. Count
    constructor and parameter occurrences, then subtract the number
    of distinct parameters. -/
theorem rank_drop (A : Alphabet rank) (P : Tuple rank n X) (Q : Tuple rank n Y)
    (larger : Above (inst P) (inst Q)) (strict : ¬ Above (inst Q) (inst P)) :
    Thesis.Tuples.measure (List.ofFn id) P < Thesis.Tuples.measure (List.ofFn id) Q :=
  Thesis.Tuples.increases _ _ A (fun i => List.mem_ofFn.mpr ⟨i,rfl⟩) ⟨larger,strict⟩

end JCA.Maximal
