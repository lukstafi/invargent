import InvarGenT.Lattice.Examples
import InvarGenT.Symbolic.Pipeline

namespace InvarGenT.Lattice.Pipeline
open Symbolic SortModel Search.Examples

def run (p : Order) (n : Nat) (terms : Bool) (f : p.Formula) :=
  diagnose p.finite.solve n terms f

theorem ok {p : Order} {n : Nat} {terms : Bool} {f : p.Formula} (h : run p n terms f) :
    ∀ w ρ, f.Holds w ρ := SortModel.accepted p.finite.trusted h

theorem alias_exact : prepare 1 Capture.original = Capture.pinned := by rfl

theorem blocked : run Capture.one 1 true Capture.original = false :=
  Bool.eq_false_iff.mpr fun h => Capture.reject (ok h)

theorem dependent : run Capture.one 1 true Capture.dependent = false :=
  Bool.eq_false_iff.mpr fun h => Capture.reject_dependent (ok h)

theorem complement_requires_witness :
    run plain 1 false asBits = true ∧ run plain 1 true asBits = false := by decide

def rhs : plain.Formula := plain.eq (.var 0) (.var 1)

def delayed : plain.Formula := .ex [1] (.all [0] rhs)

def visible : plain.Formula := .all [0] (.ex [1] rhs)

theorem order_matters : run plain 1 true visible = true ∧ run plain 1 true delayed = false := by
  decide

theorem out_of_scope :
    supply [] [] (binding 1 (Term.var (M := plain.model) 0)) rhs = none := by rfl

def witness (v : BitVec 1) := binding 1 (Term.lit (M := plain.model) v)

def demand : plain.Formula := plain.eq (.var 1) plain.top

def offered (v : BitVec 1) := (supply [] [] (witness v) demand).getD .top

theorem offered_eq (v : BitVec 1) : supply [] [] (witness v) demand = some (offered v) := by
  rfl

theorem wrong_term :
    run plain 1 true (offered 0) = false ∧ run plain 1 true (offered 1) = true := by
  have norm (v : BitVec 1) : prepare 1 (offered v) = prepare 0 (offered v) := by
    let a := Test.eq (M := plain.model) (.var 1) (.lit v)
    change clean (Form.all [1] (.imp (opposite [a]) (pass (.ex [] demand)))) = _
    have eq : opposite [a] = [a] := by unfold a; rw [opposite,opposite]
    rw [eq]; rfl
  simp only [run,diagnose,norm]
  decide

theorem delivered (w : plain.World) (ρ : Values plain.model.language) :
    Form.Holds w ρ (.ex [1] demand) :=
  supplied_sound plain.finite.trusted (offered_eq 1) wrong_term.2 w ρ

def cycle : plain.Formula := .ex [0] (plain.eq (.var 0) (plain.join (.var 0) plain.top))

theorem cyclic_def : run plain 1 false cycle = true ∧ run plain 1 true cycle = false := by decide

theorem timeout : run plain 0 true (offered 1) ∧
    diagnose (fun _ => .unknown) 0 true (offered 1) = false := by decide

def shadowed : plain.Formula :=
  .imp [Test.eq (M := plain.model) (.var 1) plain.top] (.all [1] demand)

theorem capture_control :
    verify plain.model.constants plain.finite.solve shadowed ∧
    ¬fresh [] shadowed ∧ run plain 0 false shadowed = false ∧
    plain.finite.valid shadowed = false := by decide

end InvarGenT.Lattice.Pipeline
