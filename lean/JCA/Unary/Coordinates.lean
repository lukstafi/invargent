import JCA.Unary.Lengths
import InvarGenT.Linear.Presburger

namespace JCA.Unary
open InvarGenT.Indexed
variable {A X : Type} [DecidableEq X]

/-- Only unknowns occurring in the written equations need coordinates. -/
def collect : Expr A X → List X
  | [] => []
  | .inl _ :: t => collect t
  | .inr x :: t =>
    let tail := collect t
    if x ∈ tail then tail else x :: tail

theorem mem_collect {x : X} {w : Expr A X} :
    x ∈ collect w ↔ Sum.inr x ∈ w := by
  induction w with
  | nil => simp [collect]
  | cons z zs ih =>
    cases z with
    | inl => simp [collect,ih]
    | inr y =>
      by_cases e : x = y
      · subst y
        by_cases h : x ∈ collect zs <;> simp [collect,h]
      · by_cases h : y ∈ collect zs <;> simp [collect,h,e,ih]

theorem collect_nodup (w : Expr A X) : (collect w).Nodup := by
  induction w with
  | nil => exact .nil
  | cons z zs ih =>
    cases z with
    | inl => exact ih
    | inr x =>
      by_cases h : x ∈ collect zs <;> simp [collect,h,ih]

theorem collect_length (w : Expr A X) : (collect w).length ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    cases z with
    | inl => exact Nat.le_succ_of_le ih
    | inr x =>
      by_cases h : x ∈ collect zs <;> simp [collect,h] <;> omega

def support (s : System A X) := collect (symbols s)

theorem get_index {xs : List X} {x} (mem : x ∈ xs) :
    xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases eq : y = x
    · subst y; simp
    · have tail : x ∈ ys := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr eq,ih tail]

def valuation (xs : List X) (l : X → Nat) : Val :=
  fun i => ((xs[i]?).map l).getD 0

def read (xs : List X) (ρ : Val) : X → Nat :=
  fun x => (ρ (xs.idxOf x)).toNat

def Nonneg (xs : List X) (ρ : Val) := ∀ x ∈ xs, 0 ≤ ρ (xs.idxOf x)

theorem index_value {xs : List X} {x : X} (m : x ∈ xs) (l : X → Nat) :
    valuation xs l (xs.idxOf x) = (l x : Int) := by
  simp [valuation,get_index m]

theorem nonnegative (xs : List X) (l : X → Nat) : Nonneg xs (valuation xs l) := by
  intro x m
  rw [index_value m]
  exact Int.ofNat_nonneg _

theorem read_nonneg {xs : List X} {ρ : Val} (h : Nonneg xs ρ) {x} (m : x ∈ xs) :
    (read xs ρ x : Int) = ρ (xs.idxOf x) :=
  Int.toNat_of_nonneg (h x m)

end JCA.Unary
