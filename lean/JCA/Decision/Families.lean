import JCA.Decision.Examples
import JCA.Decision.Semi

namespace JCA.Decision.Controls
open Pattern Certificate

namespace Separate
def demand (b : Bool) : Constraint finite (Fin 1) := [⟨hole 0,node b Fin.elim0⟩]
def input := moves ([] : List (Fin 1))
instance : DecidablePred input := inferInstanceAs (DecidablePred (moves ([] : List (Fin 1))))

/-- Both rows can use the same free parameter at different values. -/
example : HasPrefixAnswer input demand demand := by
  apply (semi_iff input [false,true] [false,true] demand demand all all tiny).mp
  exact ⟨1,by decide⟩

/-- The parameter cannot witness both premises at the same value. -/
example : ¬ Common input demand demand := by
  rw [← common_iff [false,true] demand demand input [false,true] all all tiny]
  decide
end Separate

namespace Compatible
def a : Term finite 3 := lift tiny.base
def active (b : Bool) : Constraint finite (Fin 3) :=
  [⟨if b then hole 0 else hole 1,a⟩]
def crossing (b : Bool) : Constraint finite (Fin 3) :=
  [⟨hole 2,if b then hole 1 else hole 0⟩]
def fixed (_ : Bool) : Constraint finite (Fin 3) := [⟨hole 2,hole 0⟩]

theorem only : ∀ i, InputOnly before (active i) := by
  intro i
  apply (show ((variables (active i)).all fun x => decide (before x)) = true →
      InputOnly before (active i) from
    fun ok e m x o => of_decide_eq_true (List.all_eq_true.mp ok x (covered _ e m x o)))
  cases i <;> decide

theorem together : ∃ g, ∀ i, Holds (active i) g := by
  refine ⟨fun _ => tiny.base,?_⟩
  intro i e m
  cases List.mem_singleton.mp m
  cases i <;> exact (eval_lift _ _).symm

/-- The two premises can share a witness, yet no strategy chooses
    the requested opposite input on both rows. -/
example : ¬ HasPrefixAnswer before active crossing := by
  rw [← compatible_iff [false,true] active crossing before [false,true] all all tiny only together]
  decide

example : HasPrefixAnswer before active fixed := by
  rw [← compatible_iff [false,true] active fixed before [false,true] all all tiny only together]
  decide
end Compatible

end JCA.Decision.Controls
