import JCA.Thesis.Examples
import JCA.Thesis.Finite

namespace JCA.Thesis.Examples

abbrev Bit := fun _ : Unit => Bool

def bits : Model L Bit where
  op n _ := (show Nat from n) != 0
  rel p := p.elim

def bitSolver : FiniteSide bits where
  init _ := false
  values _ := [false,true]
  all := by intro _ b; cases b <;> simp
  eq _ := inferInstanceAs (DecidableEq Bool)
  pred p := p.elim

def bitPolicy : Policy F L Unit Y :=
  { escapePolicy with
    designated := fun _ => false
    replace := fun _ => false
    weak := false }

def identity : W := ⟨Term.hole,fun _ => Expr.var⟩

def branches : Branches F L Unit Y := [(guard 0,goal 0),(guard 1,goal 1)]
def checks (answer : A) := bitPolicy.compile branches answer identity (Engine.general F L)

def verdict (answer : A) := bitSolver.probe.ready bitPolicy.sorts 0 (checks answer)

theorem bitMany : Ty.Diverse F Bit := by
  let u : Ty F Bit := .node .unit (fun i => nomatch i) (fun i => nomatch i)
  let t : Ty F Bit := .node .num (fun _ => true) (fun i => nomatch i)
  exact ⟨u,t,by intro h; cases h⟩

/-- Structural and semantic rejection are distinguished. The empty
    answer passes unification but loses the numeric consequence. -/
theorem verdicts :
    verdict link = true ∧ verdict [] = false ∧
      verdict [.types (.hole ()) (box (.hole ()))] = false := by
  decide +kernel

theorem verified_link : bitPolicy.Admissible bits branches link identity := by
  apply (bitPolicy.compile_iff bits branches link identity _
    (Engine.general_correct bitMany bitSolver.init)).mp
  exact (bitSolver.probe.ready_iff _ bitPolicy.allSorts bitSolver.exact _).mp
    ⟨0,verdicts.1⟩

def nestedVerdict (late : Bool) :=
  bitSolver.probe.batch [()] 0 ((scope late).positive nested)

theorem frozen_verdicts :
    nestedVerdict false = false ∧ nestedVerdict true = true := by
  decide +kernel

end JCA.Thesis.Examples
