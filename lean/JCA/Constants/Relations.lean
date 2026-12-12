import JCA.Constants.Base

namespace JCA.Constants
open Pattern

variable {S I : Type} {rank : S → Nat} {n : Nat}
    (U : Fin n → Prop) (D C : I → Constraint rank (Fin n))
    (R : Relation rank (Fin n))

/-- Compare answers after projecting away all auxiliary coordinates. -/
def Included (A B : Relation rank (Fin n)) := ∀ g, A g → B g

def Solution :=
  (∃ (B : Type) (E : Constraint rank (Fin n ⊕ B)), Valid U E ∧ projects E = R) ∧ Answers D C R

def Maximal :=
  Solution U D C R ∧ ∀ T, Solution U D C T → Included R T → T = R

def Principal :=
  Solution U D C R ∧ ∀ T, Solution U D C T → Included T R

theorem exists_solution : (∃ T, Solution U D C T) ↔ HasPrefixAnswer U D C := by
  constructor
  · rintro ⟨_,⟨B,E,h,rfl⟩,ok⟩
    exact ⟨B,E,h,ok⟩
  · rintro ⟨B,E,h,ok⟩
    exact ⟨projects E,⟨B,E,h,rfl⟩,ok⟩

theorem solution_iff (A : Alphabet rank) :
    Solution U D C R ↔
      (∃ (H : Type) (P : Fin n → Pattern rank H), Fresh U P ∧ inst P = R) ∧ Answers D C R := by
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨_,E,valid,rfl⟩
    obtain ⟨play,_,win⟩ := valid (fun _ => A.base)
    have sat : projects E (play (fun _ => A.base)) := ⟨_,win _⟩
    obtain ⟨P,pres⟩ := presents_of_sat sat
    have test := presentation_criterion U P A
    exact ⟨_,P,test.2.mp (test.1.mp ⟨_,_,pres,valid⟩),pres.eq.symm⟩
  · rintro ⟨_,P,fresh,rfl⟩
    exact ⟨_,_,presentation_valid U P fresh,(presentation_exact U P).eq⟩

/-- For a nonempty family, all-existential and plain answers have
    exactly the same projections. An empty family can admit the empty
    relation as a plain answer without any valid presentation. -/
theorem plain_solution (A : Alphabet rank) (i : I) :
    Solution (fun _ => False) D C R ↔
      (∃ (B : Type) (E : Constraint rank (Fin n ⊕ B)), projects E = R) ∧ Answers D C R := by
  constructor
  · rintro ⟨⟨B,E,_,eq⟩,ok⟩
    exact ⟨⟨B,E,eq⟩,ok⟩
  · rintro ⟨⟨B,E,rfl⟩,ok⟩
    obtain ⟨_,sat,_⟩ := (ok i).1
    obtain ⟨P,pres⟩ := presents_of_sat sat
    exact (solution_iff _ _ _ _ A).mpr ⟨⟨_,P,fun _ bad => bad.elim,pres.eq.symm⟩,ok⟩

variable {U D C R}

theorem Included.eq {T : Relation rank (Fin n)} (rt : Included R T) (tr : Included T R) :
    R = T := funext fun g => propext ⟨rt g,tr g⟩

theorem Principal.maximal (p : Principal U D C R) : Maximal U D C R :=
  ⟨p.1,fun _ ok sub => (p.2 _ ok).eq sub⟩

end JCA.Constants
