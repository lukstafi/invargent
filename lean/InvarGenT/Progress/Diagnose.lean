import InvarGenT.Progress.Counter

namespace InvarGenT.Progress.Screen
open Indexed View

theorem unique {p a Δ} (cap : Capture p a Δ) {Θ} (again : Capture p a Θ) : Δ = Θ := by
  induction cap generalizing Θ with
  | wild | bind => cases again; rfl
  | both _ _ l r =>
    cases again with
    | both a b => rw [l a,r b]
  | block _ ih =>
    cases again with
    | block ys => exact congrArg gather (funext fun i => ih i (ys i))

theorem computed {Γ m} {l r : Fin m → Expr} {row}
    (h : comparisons Γ l r = some row) (ρ : Val) :
    ∀ j, ∃ x y, Computes (ground ρ Γ) (l j) x ∧ Computes (ground ρ Γ) (r j) y := by
  induction m generalizing row with
  | zero => exact fun j => Fin.elim0 j
  | succ m ih =>
    rw [comparisons] at h
    obtain ⟨_,a,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨_,b,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨_,tail,_⟩ := Option.bind_eq_some.mp h
    intro j
    induction j using Fin.cases with
    | zero => exact ⟨_,_,term_sound a ρ,term_sound b ρ⟩
    | succ j =>
      exact ih (l := fun i => l i.succ) (r := fun i => r i.succ) tail j

namespace Cases
variable (c : Cases)

def different (d : Decl) : Arm → Bool
  | .unpack k _ => k.arity != d.arity
  | _ => false

/-- Every row that can match this constructor has been translated.
    A distinct arity suffices to discard a row outright. -/
def understood (d : Decl) :=
  everyArm fun i => different d (c.arms i) || (c.rows (.block d) i).isSome

variable {c}

theorem understands {d} (h : c.understood d) {i} (eq : different d (c.arms i) = false) :
    ∃ Γ row, (Head.block d).locals (c.arms i) = some Γ ∧
      comparisons Γ (c.matrix.l i) (c.matrix.r i) = some row := by
  have hit := every_iff.mp h i
  simp only [eq,Bool.false_or] at hit
  obtain ⟨row,ok⟩ := Option.isSome_iff_exists.mp hit
  rw [rows] at ok
  obtain ⟨Γ,locals,rest⟩ := Option.bind_eq_some.mp ok
  exact ⟨Γ,row,locals,rest⟩

theorem identified {d} (h : c.understood d) (i) : recognizes d (c.arms i) := by
  cases eq : c.arms i with
  | bind | wild => trivial
  | unpack k ys =>
    intro sameCtor
    have arity : k.arity = d.arity := congrArg Ctor.arity sameCtor
    obtain ⟨_,_,known,_⟩ := understands (i := i) h (by simp [eq,different,arity])
    rw [eq,Head.locals] at known
    split at known
    · exact ((same_iff ..).mp (by assumption)).symm
    · contradiction

theorem numeric {d ρ} (h : c.understood d) (i) (Δ)
    (cap : Capture (c.matrix.p i) (sketch d ρ) Δ) (j) :
    ∃ x y, Computes Δ (c.matrix.l i j) x ∧ Computes Δ (c.matrix.r i j) y := by
  have eq : different d (c.arms i) = false := by
    change Capture (c.arms i).erase (sketch d ρ) Δ at cap
    cases e : c.arms i with
    | wild | bind => rfl
    | unpack k ys =>
      rw [e] at cap
      have arity : k.arity = d.arity := congrArg Ctor.arity (same_ctor cap)
      simp [different,arity]
  obtain ⟨Γ,row,locals,test⟩ := understands h eq
  obtain ⟨Θ,pat,lift⟩ := locate (head := .block d) (a := sketch d ρ) (ρ := ρ) rfl locals
  rw [unique cap pat]
  obtain ⟨x,y,l,r⟩ := computed test ρ j
  exact ⟨x,y,lift _ _ l,lift _ _ r⟩

end Cases
end InvarGenT.Progress.Screen
