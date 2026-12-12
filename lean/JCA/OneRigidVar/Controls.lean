import JCA.OneRigidVar.Witness

namespace JCA.OneRigidVar.Controls
open Chains TreeTest

def bit : Binary.Cover Bool := ⟨[false,true],by intro b; cases b <;> simp⟩

def x : Term Bool Unit := .leaf (.inr ())
def a : Term Bool Unit := .leaf (.inl false)
def b : Term Bool Unit := .leaf (.inl true)

def pins : System Bool Bool Unit :=
  Goal.system bit bit Marks.unit false (fun i => ⟨[],x,.leaf (.inl i)⟩)

def cyclic : System Unit Bool Unit :=
  Goal.system Marks.unit bit Marks.unit false (fun _ =>
    ⟨[(.leaf false,.fork (.leaf false) (.leaf false))],x,.fork x x⟩)

def impossible : System Unit Bool Unit :=
  Goal.system Marks.unit bit Marks.unit false (fun _ => ⟨[],x,.fork x x⟩)

def nonlinear : System Unit Bool Unit :=
  Goal.system Marks.unit bit Marks.unit false (fun _ =>
    ⟨[(.leaf false,.leaf true)],.fork x (.fork x a),.fork x (.fork x b)⟩)

theorem each_pin (i : Bool) : ∃ t, (localTest pins i).accepts t :=
  ⟨.leaf i,(goal_iff ..).mpr (.refl _)⟩

theorem conflict : solve pins = none := by decide

theorem rejected : solve impossible = none := by decide

theorem accepted : solve cyclic = some (.leaf false) := by decide

theorem all_nonlinear (d : Unit → Data Bool) : nonlinear.Solves d :=
  fun _ => .fork (.refl _) (.fork (.refl _) (.hyp _ (.head _)))

theorem counter_trace : Counter.word 3 = [0,1,0,2,0,1,0] := by decide

theorem counter_reject : Counter.run 0 [0,0] = none := by decide

end JCA.OneRigidVar.Controls
