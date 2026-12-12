import InvarGenT.Linear.Pipeline
import InvarGenT.Linear.Maxima

namespace InvarGenT.Linear.Presburger.Examples
open Indexed Append

def twice (t : Indexed.Num) := times (num 2) t

def half : Indexed.F := .all [0] (.ex [1] (.and
  (.atom (le (twice m) n)) (.atom (le n (plus (twice m) (num 1))))))

def allEven : Indexed.F := .all [0] (.ex [1] (.atom (eq (twice m) n)))

def reversed : Indexed.F := .ex [1] (.all [0] (.and
  (.atom (le (twice m) n)) (.atom (le n (plus (twice m) (num 1))))))

def odd : Indexed.F := .atom (eq (twice n) (num 1))

def nonuniform : Indexed.F :=
  .and (.atom (eq n (num 5))) (.atom (eq m (num (-7))))

def unsupported : Indexed.F := .atom (le (num 0) (times n n))

def coordinates (r : Req) : Option (Option (Int × Int)) :=
  (search r).map fun result => result.map fun ρ => (ρ 0,ρ 1)

theorem divide_even_or_odd : solve (.model half) = .sat := by decide
theorem parity : solve (.model allEven) = .unsat := by decide
theorem order_matters : solve (.model reversed) = .unsat := by decide
theorem integral_gap : solve (.model odd) = .unsat := by decide
theorem model_values : coordinates (.model nonuniform) = some (some (5,-7)) := by decide
theorem counter_values :
    coordinates (.counter ⟨[],[],Maxima.positive⟩) = some (some (-1,0)) := by decide
theorem nonlinear : solve (.model unsupported) = .unknown := by decide

theorem routed : Indexed.run solve 0 half := by decide
theorem refused : Indexed.run solve 0 allEven = false := by decide

theorem universal (ρ : Val) : Indexed.valid ρ half := Indexed.checked trusted routed ρ


/-- The binder shadows a premise variable. Splitting must refuse it. -/
def shadow : Indexed.F := .imp [eq n (num 0)]
  (.all [0] (.atom (le n (plus n (num 1)))))

/-- A pinned coordinate turns into a variable when a term is moved
    across a change of world. Its product can leave the fragment. -/
def pinned : Indexed.F :=
  .ex [0] (.and (.atom (eq n (times (.const 0) m)))
    (.satEx [] (.atom (eq n (num 0)))))

theorem shadow_control :
    Indexed.run solve 0 shadow = false ∧ verify 0 shadow := by decide

theorem alias_control :
    supported pinned ∧ supported (Symbolic.SortModel.prepare 1 pinned) = false ∧
    Indexed.run solve 0 pinned ∧ Indexed.run solve 1 pinned = false ∧ verify 1 pinned := by
  decide

theorem pinned_valid (ρ : Val) : Indexed.valid ρ pinned :=
  verify_sound alias_control.2.2.2.2 ρ

/-- Unused binders leave the predicate intact. A purely modular
    occurrence still requires projection. -/
example : QF.someValues (List.range 18) (.ge (.var 18)) = .ge (.var 18) := by rfl
example : (QF.dvd 1 (.var 0)).unused 0 = false := by decide

end InvarGenT.Linear.Presburger.Examples
