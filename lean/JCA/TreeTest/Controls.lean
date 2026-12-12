import JCA.TreeTest.Family

namespace JCA.TreeTest.Controls
open Chains

inductive Stage where
  | leaf | pair | double | ghost
  deriving DecidableEq

def unit : Binary.Cover Unit := ⟨[()],by simp⟩

/-- The repeated state contributes two entries, the unreachable one none.
    Obtaining the first double requires two successive fork rounds. -/
def levels : Machine Unit Stage where
  constants := unit
  states := ⟨[.ghost,.double,.double,.pair,.leaf],by intro s; cases s <;> simp⟩
  leaf := fun _ => .leaf
  fork
    | .leaf, .leaf => .pair
    | .pair, .pair => .double
    | _, _ => .leaf

def one : Data Unit := .leaf ()
def two : Data Unit := .fork one one
def four : Data Unit := .fork two two
def x : Term Unit Unit := .leaf (.inr ())

theorem table :
    levels.table = [(.double,four),(.double,four),(.pair,two),(.leaf,one)] := by decide

theorem rule_count : levels.rules.length = 17 := by decide

theorem unreachable : levels.representative .ghost = none := by decide

theorem fallback : (levels.test .ghost x).rules = [] := by decide

theorem rejected (d : Unit → Data Unit) : ¬(levels.test .ghost x).Holds d := by
  rw [levels.test_iff]
  exact levels.unreachable unreachable _

theorem accepted : (levels.test .double x).Holds (fun _ => four) :=
  (levels.test_iff ..).mpr rfl

/-- Even a tree strictly larger than the stored representative can
    pass. Its left child reduces to the leaf state. -/
theorem compare_large :
    (levels.compare x (literal two)).Holds (fun _ => .fork (.fork four one) one) :=
  (levels.compare_iff ..).mpr rfl

/-- Ask that x be a pair and that (x,x) have a specified state. -/
def joint (s : Stage) : Family Bool Unit Unit where
  goals := ⟨[false,true],by intro b; cases b <;> simp⟩
  constants := unit
  variables := unit
  base := ()
  state := fun _ => Stage
  machine := fun _ => levels
  eqState := fun _ => inferInstance
  target := fun b => if b then s else .pair
  term := fun b => if b then .fork x x else x

theorem binary_accept :
    HasAnswer (joint .double).system.compile.D (joint .double).system.compile.C := by
  rw [Family.reduction]
  exact ⟨fun _ => two,by intro b; cases b <;> rfl⟩

theorem separately_satisfiable (i : Bool) :
    ∃ d, ((joint .pair).goal i).Holds d := by
  cases i with
  | false => exact ⟨fun _ => two,(levels.test_iff .pair x _).mpr rfl⟩
  | true => exact ⟨fun _ => one,(levels.test_iff .pair (.fork x x) _).mpr rfl⟩

theorem binary_conflict :
    ¬HasAnswer (joint .pair).system.compile.D (joint .pair).system.compile.C := by
  rw [Family.reduction]
  rintro ⟨d,h⟩
  have first : levels.eval (d ()) = .pair := h false
  have second : levels.fork (levels.eval (d ())) (levels.eval (d ())) = .pair := h true
  rw [first] at second
  contradiction

end JCA.TreeTest.Controls
