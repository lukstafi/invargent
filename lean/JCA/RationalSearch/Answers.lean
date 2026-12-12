import JCA.RationalSearch.Check
import JCA.RationalReplay.Spec

namespace JCA.RationalSearch
open RationalReplay
variable {S X B : Type} {rank : S → Nat}

/-- Two ordinary implications, with one common existential
    presentation and separate activation witnesses. -/
def Accepts (D C : Bool → Constraint rank X) (E : Constraint rank (X ⊕ B)) :=
  ∀ b, Satisfies (D b) (C b) (Rational.projects E)

def Answer (D C : Bool → Constraint rank X) :=
  ∃ (B : Type) (E : Constraint rank (X ⊕ B)), Accepts D C E

def lift (B : Type) (C : Constraint rank X) : Constraint rank (X ⊕ B) :=
  C.map (Eqn.map (Pattern.hole ∘ Sum.inl))

theorem holds_lift (C : Constraint rank X) (θ : X ⊕ B → Rational.Tree rank) :
    Rational.Holds (lift B C) θ ↔ Rational.Holds C (θ ∘ Sum.inl) := by
  rw [lift,Rational.holds_map]
  rfl

theorem with_extra (D : Constraint rank X) (E : Constraint rank (X ⊕ B))
    (θ : X ⊕ B → Rational.Tree rank) :
    Rational.Holds (E ++ lift B D) θ ↔
      Rational.Holds E θ ∧ Rational.Holds D (θ ∘ Sum.inl) := by
  rw [← holds_lift]
  exact List.forall_mem_append

theorem row_iff (D C : Constraint rank X) (E : Constraint rank (X ⊕ B)) :
    Satisfies D C (Rational.projects E) ↔
      (∃ θ, Rational.Holds (E ++ lift B D) θ) ∧
      ∀ θ, Rational.Holds (E ++ lift B D) θ → Rational.Holds (lift B C) θ := by
  simp only [with_extra,holds_lift]
  constructor
  · rintro ⟨⟨x,⟨a,sat⟩,hd⟩,all⟩
    refine ⟨⟨Sum.elim x a,sat,hd⟩,?_⟩
    rintro θ ⟨h,k⟩
    exact all _ ((Rational.projects_iff _).mpr ⟨θ,h,fun _ => rfl⟩) k
  · rintro ⟨⟨θ,h,k⟩,all⟩
    refine ⟨⟨_,(Rational.projects_iff _).mpr ⟨θ,h,fun _ => rfl⟩,k⟩,?_⟩
    rintro x ⟨b,eq⟩ hd
    exact all (Sum.elim x b) ⟨eq,hd⟩

variable [DecidableEq S] [DecidableEq X] [DecidableEq B]
    (ss : Cover S) (xs : Cover X) (bs : Cover B)

def verify (D C : Bool → Constraint rank X) (E : Constraint rank (X ⊕ B)) :=
  [false,true].all fun b => test ss (xs.sum bs) (E ++ lift B (D b)) (lift B (C b))

theorem verify_iff (A : Alphabet S) (D C : Bool → Constraint rank X)
    (E : Constraint rank (X ⊕ B)) :
    verify ss xs bs D C E = true ↔ Accepts D C E := by
  simp only [verify,List.all_eq_true,check ss _ A,← row_iff,Accepts]
  constructor
  · intro h b; exact h _ (by cases b <;> simp)
  · exact fun h b _ => h b

end JCA.RationalSearch
