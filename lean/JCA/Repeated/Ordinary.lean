import JCA.Repeated.CM2Reduction
import JCA.Repeated.SREU
import JCA.Branching.Example

/- The same machine source reaches the FSCD two-implication theorem
   without a quantifier prefix. Here its histories are compared by
   symmetric ground congruences. -/
namespace JCA.Repeated
open Binary Branching Chains

namespace Machine
variable {Q : Type} (M : Machine Q) (qs : Cover Q)

def rigid (v : Config Q) :=
  Rigid.system M.diagram (glyphs _) (visible qs) (states _) .last .last (showConfig v)

theorem rigid_iff (v : Config Q) : (∃ d, (M.rigid qs v).Solves d) ↔ M.Runs v :=
  (Rigid.reduction _ _ _ _ _ _ _).trans (M.shift_iff _)

end Machine

namespace CM2

variable (M : Code)

def rigid (x : Point) :=
  (machine M).rigid (History.alphabet (pcs M)) (Program.enter (view M x))

theorem rigid_iff (x : Point) : (∃ d, (rigid M x).Solves d) ↔ Terminates M x :=
  ((machine M).rigid_iff _ _).trans (((program M).run_iff _ _).trans (exact_run M x))

variable {S : Type} {r : S → Nat} (P : Padding r)

/-- The two ordinary branches each have a single premise and a single
    conclusion. Padding.shape applies directly to this system. -/
theorem ordinary (x : Point) :
    let E := (rigid M x).compile
    HasAnswer (P.rows E.D) (P.rows E.C) ↔ Terminates M x :=
  (P.chains (rigid M x)).trans (rigid_iff M x)

/-- In the second version one conclusion is empty. The corresponding
    premise packs the entire second call into one equation. -/
theorem required (x : Point) :
    let E := (rigid M x).compile
    HasAnswer (P.rows (exampleD E.D E.C)) (P.rows (exampleC E.C)) ↔ Terminates M x :=
  (P.example_reduction (rigid M x)).trans (rigid_iff M x)

end CM2
end JCA.Repeated
