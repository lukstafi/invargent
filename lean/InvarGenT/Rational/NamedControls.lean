import InvarGenT.Rational.Controls

namespace InvarGenT.Rational.Controls

open Symbolic (Form Request Result)

def require (A : Numbers) (a : Atom) : Form (arithmetic A.fractions) := .ex [0] (.atom a)
def demand (A : Numbers) (a : Atom) : Form (arithmetic A.fractions) := .all [0] (.atom a)

def inspect (A : Numbers) (p : Form (arithmetic A.fractions)) (result : Result) :=
  (Symbolic.split p).map fun obligation =>
    let r := Symbolic.route (constants A.fractions) obligation
    Translation.solve (front A) (fun _ => result) r

/-- Kernel-level tests include the closed SAT path and the path through
    universal closure. Values here stand for the solver's raw answers. -/
theorem named_controls (A : Numbers) :
    inspect A (require A (.eq square (.whole 2))) .sat = [.unknown] ∧
    inspect A (require A (.eq square (.whole (-1)))) .unsat = [.unsat] ∧
    inspect A (demand A (.le (.whole 0) square)) .unsat = [.unsat] ∧
    inspect A (demand A (.le square (.whole 1))) .sat = [.unknown] ∧
    inspect A (require A (.eq (.times (.whole 2) x) (.whole 1))) .sat = [.sat] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem residual_control (A : Numbers) (answer : Result) :
    inspect A (.all [2] (.ex [0] (.atom (Atom.eq square y)))) answer = [.unknown] := rfl

/-- Each input gets an integer witness for its floor. This remains
    linear despite the alternation between the two sorts. -/
def floor_obligation (A : Numbers) : Form (arithmetic A) :=
  .all [0] (.ex [1] (.atom (Atom.floor x 0)))

theorem floor_query (A : Numbers) :
    (translate (floor_obligation A) Integers .start).facts.nonlinear = false := rfl

theorem floor_point (A : Numbers) (v : A.V) :
    ∃ i : Int, A.le (A.cast i) v ∧ ¬ A.le (A.cast (i+1)) v := by
  let j := A.ceil (A.neg v)
  refine ⟨-j,?_,?_⟩
  · rw [← A.reverse,A.neg_cast,Int.neg_neg,A.ceil_le]
    exact Int.le_refl _
  · intro bad
    have h := (A.reverse v (A.cast (-j+1))).mpr bad
    rw [A.neg_cast,A.ceil_le] at h
    change j ≤ -(-j+1) at h
    omega

theorem floor_valid (A : Numbers) (ρ : Env A) :
    Form.Holds () ρ (floor_obligation A) := by
  have link : Link A .start (nums ρ) (ints ρ) ρ := ⟨rfl,rfl⟩
  apply (translate_iff _ _ _ _ _ link).mp
  change (Query.allNum (.someShared (I := Int)
    (Atom.emit (Layout.start.num 0 |>.int 0).integers
      ((Atom.floor x 0).rename (Layout.start.num 0 |>.int 0).key)))).holds A (nums ρ) (ints ρ)
  rw [Query.holds_allNum]
  intro v
  obtain ⟨i,lo,hi⟩ := floor_point A v
  refine ⟨i,?_⟩
  rw [Atom.emit_iff]
  exact ⟨lo,hi⟩

end InvarGenT.Rational.Controls
