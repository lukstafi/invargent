import InvarGenT.Linear.Presburger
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

end InvarGenT.Linear.Presburger.Examples
