import JCA.Repeated.Change

namespace JCA.Repeated.Fixed
open Binary Branching Chains

variable {I C X S : Type} [DecidableEq I] [DecidableEq C]
  (B : System I C X) (l : I → Chains.Term C X)

def setLeft : System I C X := { B with lhs := l }

def goals := (setLeft B l).augment.leftGoal

theorem change_compiled :
    changeLhs (B.augment.target none) (goals B l) =
      (setLeft B l).augment.target none := by
  have rhs : (setLeft B l).augment.rightGoal none = B.augment.rightGoal none := by
    funext g; cases g <;> rfl
  simp only [changeLhs,System.target,goals,rhs]
  rfl

def C' := result (goals B l) B.compile

theorem true_fixed : C' B l true = B.compile.C true := by
  apply fixed_result
  intro i h
  cases i with
  | synchronize => rfl
  | _ => contradiction

theorem changed :
    HasAnswer B.compile.D (C' B l) ↔ ∃ d, (setLeft B l).Solves d := by
  have h := reduction (goals B l) B.compile (atom none B.base)
  rw [show changeLhs (B.augment.target none) (goals B l) =
    (setLeft B l).augment.target none from change_compiled B l] at h
  exact h.trans (((setLeft B l).augment.chains none).trans
    (exists_congr (setLeft B l).augment_iff))

variable {r : S → Nat} (P : Padding r)

def D := P.rows B.compile.D
def C0 := P.rows (C' B l)

def H := P.rows (exampleD B.compile.D B.compile.C)
def only := P.rows (exampleC (C' B l))

theorem fixed_C : C0 B l P true = P.rows B.compile.C true := by
  rw [C0,Padding.rows,true_fixed]; rfl

theorem fixed_H : H B P = P.rows (exampleD B.compile.D (C' B l)) := by
  funext i
  cases i with
  | false => rfl
  | true => simp only [H,Padding.rows,exampleD,true_fixed]

theorem ordinary :
    HasAnswer (D B P) (C0 B l P) ↔ ∃ d, (setLeft B l).Solves d :=
  (P.reflect_iff B.compile (C' B l)).trans (changed B l)

theorem example_iff :
    HasAnswer (H B P) (only B l P) ↔ ∃ d, (setLeft B l).Solves d := by
  rw [fixed_H B l]
  exact (P.partial_iff B.compile (C' B l)).trans (ordinary B l P)

theorem shape (b : Bool) :
    (D B P b).length = 1 ∧ (C0 B l P b).length = 1 ∧
    (H B P b).length = 1 ∧ (only B l P b).length = if b then 0 else 1 := by
  have short : (C' B l b).length = 1 := by
    simp [C',result,Signature.translate,Row.packed]
  refine ⟨(P.shape B b).1,?_,(P.example_shape B b).1,?_⟩
  · rw [C0,Padding.row_length,short]
  · rw [only,Padding.row_length]
    cases b
    · exact short
    · rfl

end JCA.Repeated.Fixed
