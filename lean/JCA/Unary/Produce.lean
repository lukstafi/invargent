import JCA.Unary.Certificate
import JCA.Unary.Solver

namespace JCA.Unary.Bits
open InvarGenT InvarGenT.Indexed InvarGenT.Linear
variable {A X : Type} [DecidableEq X]

/-- Add length bounds to the solver request when the output must be
    a certificate of a known width. -/
def upper (xs : List X) (n : Nat) : List X → Indexed.F
  | [] => .top
  | x :: t => .and (.atom (Symbolic.SortModel.Test.le (M := integers)
      (.app Op.add (.var (xs.idxOf x)) (.lit (1 : Int))) (.lit (Int.ofNat n))))
      (upper xs n t)

def bounded (s : System A X) : Indexed.F :=
  .and (formula s) (upper (support s) (2 ^ size s) (support s))

theorem supported (s : System A X) : Presburger.supported (bounded s) := by
  have all (ys : List X) :
      Presburger.supported (upper (support s) (2 ^ size s) ys) := by
    induction ys with
    | nil => rfl
    | cons x t ih => exact (Bool.and_eq_true ..).mpr ⟨rfl,ih⟩
  exact (Bool.and_eq_true ..).mpr ⟨fragment _,all _⟩

theorem upper_iff (xs ys : List X) (ρ : Val) (n : Nat) :
    valid ρ (upper xs n ys) ↔ ∀ x ∈ ys, ρ (xs.idxOf x) + 1 ≤ (n : Int) := by
  induction ys with
  | nil => simp [valid,upper]
  | cons x ys ih =>
    rw [List.forall_mem_cons,← ih]
    rfl

theorem encodable {s : System A X} (yes : Sat s) :
    (Symbolic.Request.model (L := integers.language) (bounded s)).Sat := by
  obtain ⟨σ,h⟩ := yes
  obtain ⟨l,ok,lt⟩ := (Small.bounded_iff s).mp ⟨_,balanced h⟩
  refine ⟨(),valuation (support s) l,?_,(upper_iff ..).mpr ?_⟩
  · exact (exact_formula (s := s) (l := l) (fun _ h => index_value h l)).mpr ok
  · intro x m
    rw [index_value m]
    have bound : l x < 2 ^ size s := lt x
    omega

def produce (s : System A X) : Option (List Bool) :=
  (Presburger.search (.model (bounded s))).join.map
    (fun ρ => certificate s (read (support s) ρ))

theorem verified {s : System A X} {bs : List Bool} (e : produce s = some bs) :
    check s bs := by
  unfold produce at e
  cases h : Presburger.search (.model (bounded s)) with
  | none => simp [h] at e
  | some ans =>
    cases ans with
    | none => simp [h] at e
    | some ρ =>
      simp [h] at e
      subst bs
      have ok : valid ρ (bounded s) := Presburger.search_matches h
      have cap := (upper_iff _ _ ρ (2 ^ size s)).mp ok.2
      have nn : Nonneg (support s) ρ := (bounds_iff ..).mp ok.1.1
      refine accepts (decode_model (s := s) (ρ := ρ) ok.1) ?_
      intro x m
      have := read_nonneg nn m
      have up := cap x m
      omega

theorem produce_iff [Subsingleton A] (s : System A X) :
    (produce s).isSome ↔ Sat s := by
  constructor
  · intro ok
    obtain ⟨bs,e⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨_,sound (verified e)⟩
  · intro h
    have yes := (Presburger.correct (r := .model (bounded s)) (supported s)).1.mpr (encodable h)
    unfold produce
    unfold Presburger.solve at yes
    cases eq : Presburger.search (.model (bounded s)) with
    | none => simp [eq] at yes
    | some ans => cases ans <;> simp_all

end JCA.Unary.Bits
