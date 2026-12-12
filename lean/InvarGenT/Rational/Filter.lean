import InvarGenT.Rational.Polarity
import InvarGenT.Symbolic.Fresh

namespace InvarGenT.Rational
open Symbolic (Result Request)
variable {Γ : Type}

/-- Two facts used by Checker.query. For a closed SAT check, residual
    is false because the body is unquantified. For validity checks it
    can include a real quantifier hidden in a declaration. -/
structure Facts where
  nonlinear : Bool
  residual : Bool
deriving DecidableEq, Repr

def Facts.filter (facts : Facts) (raw : Result) : Result :=
  if facts.nonlinear then
    if facts.residual then .unknown else
      match raw with
      | .sat => .unknown
      | other => other
  else raw

/-- A front end may mark more queries nonlinear or undecided. -/
def Facts.Conservative (facts : Facts) (p : Query Γ) :=
  (facts.nonlinear = false → p.compile.isSome) ∧
  (facts.nonlinear → facts.residual = false → p.directed true)

def Query.facts (p : Query Γ) : Facts := ⟨!p.compile.isSome,!p.directed true⟩

theorem Query.conservative (p : Query Γ) : p.facts.Conservative p := by
  simp [Facts.Conservative,facts]

def Accurate (p : Prop) : Result → Prop
  | .sat => p
  | .unsat => ¬ p
  | .unknown => True

/-- A model of the larger sort might use an irrational witness or
    counterexample. Both interpretations of SAT need the same guard. -/
theorem filter_correct (A : Numbers) {p : Query Γ} {facts : Facts}
    (ok : facts.Conservative p) {raw : Result} (solver : Accurate (p.Sat A) raw) :
    Accurate (p.Sat A.fractions) (facts.filter raw) := by
  by_cases nl : facts.nonlinear = true
  · cases res : facts.residual with
    | true => simp [Facts.filter,nl,res,Accurate]
    | false =>
      have h := Query.directed_sat A (ok.2 nl res)
      cases raw with
      | unsat => simpa [Facts.filter,nl,res,Accurate] using mt h solver
      | _ => simp [Facts.filter,nl,res,Accurate]
  · have lin := ok.1 (Bool.eq_false_iff.mpr nl)
    simpa [Facts.filter,nl,Query.linear_sat A lin] using solver

/-- Explicit interface to the named-variable splitter. A translation
    relates a symbolic request to a satisfiability formula *over Q*. -/
structure Translation (A : Numbers) (P : Prop) where
  Shared : Type
  body : Query Shared
  correct : body.Sat A.fractions ↔ P
  facts : Facts
  conservative : facts.Conservative body

namespace Translation
variable {A : Numbers} {L : Symbolic.Language}

abbrev Front (A : Numbers) (L : Symbolic.Language) :=
  ∀ r : Request L, Translation A r.Sat

def solve (front : Front A L) (raw : Request L → Result) (r : Request L) :=
  (front r).facts.filter (raw r)

def Sound (front : Front A L) (raw : Request L → Result) :=
  ∀ r, Accurate ((front r).body.Sat A) (raw r)

theorem accurate {front : Front A L} {raw : Request L → Result}
    (solver : Sound front raw) (r : Request L) : Accurate r.Sat (solve front raw r) := by
  have h := filter_correct A (front r).conservative (solver r)
  rw [(front r).correct] at h
  exact h

theorem trusted {front : Front A L} {raw : Request L → Result}
    (solver : Sound front raw) : Symbolic.Trusted (solve front raw) := by
  constructor
  · intro q unsat
    have h := accurate solver (.counter q)
    rw [unsat] at h; exact h
  · intro p sat
    have h := accurate solver (.model p)
    rw [sat] at h; exact h

theorem checked {front : Front A L} {raw : Request L → Result} (solver : Sound front raw)
    {k : Symbolic.Constants L} {p : Symbolic.Form L}
    (ok : Symbolic.check k (solve front raw) p) (w : L.World) (ρ : Symbolic.Values L) :
    Symbolic.Form.Holds w ρ p :=
  Symbolic.sound (trusted solver) ok w ρ

end Translation
end InvarGenT.Rational
