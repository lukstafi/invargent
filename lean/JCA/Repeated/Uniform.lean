import JCA.Repeated.Universal
import JCA.Repeated.Plain

namespace JCA.Repeated
open Binary Branching LinearExamples History

/-- Both ordinary implications use fixed premises. One conclusion
    depends on the input. The second premise can alternatively include
    the entire fixed conclusion and serve as a required example. -/
structure Pair (X : Type) {S : Type} (r : S → Nat) where
  V : Type
  vars : Cover V
  eq : DecidableEq V
  d : Constraint r V
  e : Constraint r V
  h : Constraint r V
  c : Constraint r V
  q : X → Constraint r V

namespace Pair
open Fixed
attribute [local instance] Programs.Fixed.sameSlot

variable {A B U X S : Type} [DecidableEq A] [DecidableEq B] [DecidableEq U] {r : S → Nat}
  (Dg : Diagram A B U) (as : Cover A) (bs : Cover B) (us : Cover U) (a : A) (b : B)
  (P : Padding r) (input : X → T B)

def family (B0 : Chains.System Rigid.Index (Rigid.Sym A B U) Bool) : Pair X r :=
  ⟨_,B0.compile.variables,inferInstance,D B0 P false,D B0 P true,H B0 P true,other B0 P,
    fun x => conclusion B0 (Rigid.left (input x)) P⟩

def build : Pair X r := family P input (Rigid.system Dg as bs us a b (.atom b))

def Correct (F : Pair X r) (accepts : X → Prop) :=
  F.d.length = 1 ∧ F.e.length = 1 ∧ F.h.length = 1 ∧ F.c.length = 1 ∧
  ∀ x, (F.q x).length = 1 ∧
    (HasAnswer (branches F.d F.e) (branches (F.q x) F.c) ↔ accepts x) ∧
    (HasAnswer (branches F.d F.h) (branches (F.q x) []) ↔ accepts x)

theorem correct (accepts : X → Prop) (h : ∀ x, Dg.Shift (input x) ↔ accepts x) :
    (build Dg as bs us a b P input).Correct accepts := by
  let B := Rigid.system Dg as bs us a b (.atom b)
  refine ⟨(P.shape B false).1,(P.shape B true).1,(P.example_shape B true).1,(P.shape B true).2,?_⟩
  intro x
  let l := Rigid.left (U := U) (A := A) (input x)
  have eq := (Rigid.reduction Dg as bs us a b (input x)).trans (h x)
  have ordinary : branches (D B P false) (D B P true) = D B P := by funext i; cases i <;> rfl
  have required : branches (D B P false) (H B P true) = H B P := by funext i; cases i <;> rfl
  change (conclusion B l P).length = 1 ∧
    (HasAnswer (branches (D B P false) (D B P true))
      (branches (conclusion B l P) (other B P)) ↔ _) ∧
    (HasAnswer (branches (D B P false) (H B P true)) (branches (conclusion B l P) []) ↔ _)
  rw [ordinary,required]
  exact ⟨(shape B l P false).2.1,(both B l P).trans eq,(one B l P).trans eq⟩

variable (F : Pair X r) {accepts : X → Prop}

theorem sample_exists (ok : F.Correct accepts) (pos : ∃ x, accepts x) :
    ∃ a : F.V → Pattern r F.V, MGU F.h a := by
  obtain ⟨x,h⟩ := pos
  obtain ⟨_,_,ans⟩ := (ok.2.2.2.2 x).2.2.mpr h
  obtain ⟨_,_,sat⟩ := (ans true).1
  exact mgu_of_holds sat

theorem plain_iff (ok : F.Correct accepts) {a} (mgu : MGU F.h a) (x : X) :
    Plain F.d (F.q x) [a] ↔ accepts x :=
  (as_plain _ _ mgu).trans (ok.2.2.2.2 x).2.2

variable [DecidableEq S]

def pattern : F.V → Pattern r F.V :=
  letI := F.eq
  (Decision.unify F.h).getD Pattern.hole

theorem computed (A : Alphabet r) (ok : F.Correct accepts) (pos : ∃ x, accepts x) (x : X) :
    Plain F.d (F.q x) [F.pattern] ↔ accepts x := by
  letI := F.eq
  obtain ⟨_,mgu⟩ := F.sample_exists ok pos
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp
    ((Decision.unify_iff A.base F.h).mpr ((satisfiable_iff A.base).mpr ⟨_,mgu⟩))
  apply F.plain_iff ok
  simp only [pattern,hit,Option.getD_some]
  exact Decision.unify_mgu hit

end Pair
end JCA.Repeated
