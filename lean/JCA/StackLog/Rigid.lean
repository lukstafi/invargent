import JCA.StackLog.Table
import JCA.StackLog.Write
import JCA.Counter.Reduction

namespace JCA.StackLog
open Chains Stacks
variable {Q A : Type}

variable (M : List (Edge Q A)) (qs : Binary.Cover Q) (as : Binary.Cover A)
    [DecidableEq Q] [DecidableEq A] (z : Config Q A)
    {X : Type} (trace output : X) (input : Term (Token M) X)

def check : TreeTest.Goal (Token M) X :=
  (parser M qs as).compare (.fork (.leaf (.inr trace)) (.leaf (.inr output)))
    (.fork (.leaf (.inl .stop)) (.leaf (.inl .nil)))

theorem check_iff (d : X → Log M) :
    (check M qs as trace output).Holds d ↔ parse M (.fork (d trace) (d output)) = .accept := by
  rw [check,TreeTest.Machine.compare_iff,table]
  rfl

def row (b : Bool) : TreeTest.Goal (Token M) X where
  rules := Projection.rules (tokens M qs as) (image M z b)
  lhs := .leaf (.inr trace)
  rhs := if b then .leaf (.inr output) else .fork input (.leaf (.inr output))

def goals : Option Bool → TreeTest.Goal (Token M) X
  | none => check M qs as trace output
  | some b => row M qs as z trace output input b

def system (xs : Binary.Cover X) :=
  TreeTest.Goal.system Counter.three (tokens M qs as) xs .nil (goals M qs as z trace output input)

omit [DecidableEq Q] [DecidableEq A] in
theorem row_iff (d : X → Log M) (x : Config Q A) (h : value d input = record M x) (b : Bool) :
    (row M qs as z trace output input b).Holds d ↔ read M z b (d trace) =
      if b then read M z b (d output) else .fork (record M x) (read M z b (d output)) := by
  rw [row,TreeTest.Goal.Holds,Projection.equates_iff _ _ (closed M z b)]
  cases b
  · change read M z false (d trace) =
      read M z false (.fork (value d input) (d output)) ↔ _
    rw [h,read_fork,read_record]; rfl
  · rfl

theorem solves (xs : Binary.Cover X) (d : X → Log M) (x : Config Q A)
    (h : value d input = record M x) :
    (system M qs as z trace output input xs).Solves d ↔
    Valid M z x (d trace) (d output) := by
  rw [system,TreeTest.Goal.system_iff]
  simp [Option.forall,Bool.forall_bool,goals,check_iff,row_iff M qs as z trace output input d x h,Valid]

/-- Three goals with two variables. The first variable describes
    the operations. The second lists the configurations reached. -/
def rigid (x : Config Q A) :=
  system M qs as z false true (TreeTest.literal (record M x)) Counter.pair

theorem reduction (x : Config Q A) : (∃ d, (rigid M qs as z x).Solves d) ↔ Stacks.Run M x z := by
  rw [← valid_iff]
  have iff (d) : (rigid M qs as z x).Solves d ↔ Valid M z x (d false) (d true) :=
    solves M qs as z false true _ _ d x (TreeTest.value_literal ..)
  constructor
  · rintro ⟨d,h⟩; exact ⟨_,_,(iff d).mp h⟩
  · rintro ⟨t,u,h⟩; exact ⟨fun b => if b then u else t,(iff _).mpr h⟩

end JCA.StackLog
