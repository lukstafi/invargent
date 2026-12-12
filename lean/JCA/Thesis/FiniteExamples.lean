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

namespace JCA.Thesis.Examples

theorem rejected_without_link : ¬ bitPolicy.Admissible bits branches [] identity :=
  mt (bitSolver.verify_iff (Engine.general_correct bitMany bitSolver.init)
    bitPolicy branches [] identity).mpr (Bool.eq_false_iff.mp verdicts.2.1)

def singleton : Signature Unit Unit := ⟨fun _ => 0,fun _ => 0,fun _ i => nomatch i⟩

def product : Flat singleton := ⟨(),fun _ => rfl,rfl⟩

def universal : Scope Unit Y :=
  { scope false with
    q := { (scope false).q with
      types := ⟨fun _ => True,fun _ => 0,fun {_ _} _ => Subsingleton.elim ..⟩ }
    typeDec := fun _ => .isTrue trivial }

def uniqueType : Formula singleton L Unit Y :=
  [.types (.hole ()) (.node () (fun i => nomatch i) (fun i => nomatch i))]

/-- In the single-constant case the only constructor covers the whole
    carrier. Applying the distinct-root test here would be unsound. -/
theorem singleton_control :
    (universal.positive uniqueType).isNone = true ∧
    bitSolver.probe.batch [()] 0 ((product.engine L).positive universal uniqueType) = true := by
  decide +kernel

theorem singleton_valid : universal.q.Wins (uniqueType.Holds bits) :=
  ((product.engine_correct bits bitSolver.init).positive universal uniqueType).mp
    ((bitSolver.batch_zero (sorts := [()]) (by simp) _).mp singleton_control.2)

end JCA.Thesis.Examples
