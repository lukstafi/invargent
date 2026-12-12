import InvarGenT.Rational.Irrational
import InvarGenT.Rational.Bridge

namespace InvarGenT.Rational.Controls
open Symbolic (Result)

def noneInt (_ : Unit) : Integers := fun _ => 0
def x : Term := .var (.num 0)
def y : Term := .var (.num 1)
def square : Term := .times x x
def root (k : Int) : Query Unit := .eq noneInt square (.whole k)
def nonnegative : Query Unit := .cmp noneInt (.whole 0) square
def bounded : Query Unit := .cmp noneInt square (.whole 1)

theorem root_iff (A : Numbers) (k : Int) :
    (root k).Sat A ↔ ∃ v, A.prod v v = A.cast k := by
  simp only [Query.Sat,root,Query.holds_eq,Term.whole_eval]
  exact ⟨fun ⟨_,ρ,h⟩ => ⟨ρ 0,h⟩,fun ⟨v,h⟩ => ⟨(),fun _ => v,h⟩⟩

theorem no_rational (A : Numbers) : ¬ (root 2).Sat A.fractions := by
  rw [root_iff]
  exact fun ⟨v,h⟩ => A.no_rational_root v h

/-- The same formula can be a witness search or the counterexample
    search for “no square equals two”. Blindly accepting SAT breaks
    both readings. -/
theorem two_readings (A : Numbers) (realRoot : ∃ v, A.prod v v = A.cast 2) :
    (root 2).Sat A ∧ ¬ (root 2).Sat A.fractions ∧
    ¬ (root 2).neg.Valid A ∧ (root 2).neg.Valid A.fractions ∧
    (root 2).facts.filter .sat = .unknown := by
  have sat := (root_iff A 2).mpr realRoot
  refine ⟨sat,no_rational A,?_,?_,by decide⟩
  · obtain ⟨σ,ρ,h⟩ := sat
    exact fun valid => valid σ ρ h
  · exact fun σ ρ h => no_rational A ⟨σ,ρ,h⟩

theorem negative (A : Numbers) (order : A.Positive) :
    ¬ (root (-1)).Sat A ∧ (root (-1)).facts.filter .unsat = .unsat := by
  refine ⟨?_,by decide⟩
  rw [root_iff]
  rintro ⟨v,h⟩
  have p := A.square_nonnegative order v
  rw [h,A.cast_le] at p; contradiction

theorem universal (A : Numbers) (order : A.Positive) :
    ¬ nonnegative.neg.Sat A ∧ nonnegative.Valid A.fractions ∧
      nonnegative.neg.facts.filter .unsat = .unsat := by
  have h : nonnegative.Valid A := by
    intro σ ρ
    rw [nonnegative,Query.holds,Term.whole_eval]
    exact A.square_nonnegative order (ρ 0)
  exact ⟨(Query.counter_iff A nonnegative).mpr h,Query.directed_valid A (by decide) h,
    by decide⟩

theorem concrete_counter (A : Numbers) : ¬ bounded.Valid A := by
  intro valid
  specialize valid () (fun _ => A.cast 2)
  rw [bounded,Query.holds,Term.whole_eval] at valid
  change A.le (A.prod (A.cast 2) (A.cast 2)) (A.cast 1) at valid
  rw [A.prod_cast,A.mul_cast,A.cast_le] at valid
  contradiction

/-- The conservative policy also discards a genuine rational
    counterexample to the upper bound. -/
theorem lost_counter (A : Numbers) :
    ¬ bounded.Valid A.fractions ∧ bounded.neg.facts.filter .sat = .unknown :=
  ⟨concrete_counter A.fractions,by decide⟩

def residual : Query Unit := (.someNum (root 2) : Query Unit).neg

theorem hidden_existential :
    residual.facts = ⟨true,true⟩ ∧ ∀ raw, residual.facts.filter raw = .unknown :=
  ⟨by decide,fun _ => rfl⟩

def cancelled : Query Unit := .cmp noneInt
  (.plus (.times x y) x) (.plus y (.times y x))

theorem cancellation : cancelled.facts.nonlinear = false := by decide

def half : Query Unit := .someNum (.eq noneInt (.times (.whole 2) x) (.whole 1))

theorem linear_witness (A : Numbers) :
    half.Sat A.fractions ∧ half.facts.filter .sat = .sat := by
  refine ⟨(Query.linear_sat A (p := half) (by decide)).mpr ?_,by decide⟩
  refine ⟨(),fun _ => A.cast 0,A.divide 2 (A.cast 1),?_⟩
  rw [Query.holds_eq,Term.whole_eval,Term.eval,Term.whole_eval,A.prod_cast]
  exact A.divisible (by decide) _

def product : Term :=
  .times (.times (.rat 1 2 (by decide)) (.var (.int 0)))
    (.times (.rat 1 3 (by decide)) (.var (.int 1)))

theorem scale_once :
    product.normalize.den = 6 ∧
    product.normalize.subtract (Term.var (.int 2)).normalize =
      [⟨[.int 2],-6⟩,⟨[.int 0,.int 1],1⟩] := by decide

end InvarGenT.Rational.Controls
