import JCA.RigidBits.Search
import JCA.RigidBits.Size

namespace JCA.RigidBits.Controls
open Chains

def a : Data Unit := .leaf ()
def b := Data.fork a a
def x : Term Unit Bool := .leaf (.inr false)
def y : Term Unit Bool := .leaf (.inr true)
def c : Term Unit Bool := .leaf (.inl ())

/-- With no hypotheses, the first equation forces x = f(a,a)
    and y = a. Only the positive instance supplies the second
    equation with a hypothesis identifying these two ground terms. -/
def problem (positive : Bool) : RigidCode.Instance :=
  restore (([],.fork x y,.fork (.fork c c) c),
    (if positive then [(a,b)] else [],.fork y y,.fork x x))

def first : DAG.Bits :=
  [false,
   true,false,true,false,false,true,true,
   true,true,false,false,false,false,false,false]

def second : DAG.Bits :=
  [true,false,true,true,false,true,true,
   true,false,true,false,false,true,false]

def yes := first ++ [true,false,false,true,false,false] ++ second
def no := first ++ [false] ++ second
def solution : DAG.Bits := [true,false,false,false]

theorem positive_bits : pack (problem true) = yes := rfl
theorem negative_bits : pack (problem false) = no := rfl
theorem cert_bits : cert.pack (b,a) = solution := rfl

theorem positive : RigidCode.Yes (problem true) := by
  refine ⟨subst (b,a),?_⟩
  intro i
  cases i
  · exact .refl _
  · have h : Equates [(a,b)] a b := .hyp _ (.head _)
    exact .fork h h

theorem literal {s t : Data Unit} (h : Equates [] s t) : s = t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k
  | hyp _ m => contradiction
  | fork _ _ l r => rw [l,r]

theorem negative : ¬ RigidCode.Yes (problem false) := by
  rintro ⟨d,h⟩
  have h₁ : Data.fork (d false) (d true) = .fork b a := literal (h false)
  have h₂ : Data.fork (d true) (d true) = .fork (d false) (d false) := literal (h true)
  obtain ⟨hx,hy⟩ := Data.fork.inj h₁
  exact Data.noConfusion (hy.symm.trans ((Data.fork.inj h₂).1.trans hx))

theorem accepts : Yes yes := by rw [← positive_bits,pack_iff]; exact positive
theorem rejects : ¬ Yes no := by rw [← negative_bits,pack_iff]; exact negative

theorem never (k : Nat) : (seek no k).isSome = false :=
  Bool.eq_false_iff.mpr fun h => rejects ((search_iff _).mp ⟨k,h⟩)

#guard verify yes solution
#guard !verify no solution
#guard !verify yes (solution ++ [false])
#guard seek yes 0 == none
#guard seek yes 1 == some solution
#guard seek no 2 == none
#guard (decode yes.dropLast).isNone
#guard (decode (no ++ [true])).isNone

-- Ground congruence does not decompose an equality of two forks.
#guard !Congruence.check [(.fork a a,.fork a b)] a b

end JCA.RigidBits.Controls
