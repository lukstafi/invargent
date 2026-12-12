import JCA.Unary.Coordinates

namespace JCA.Unary
open InvarGenT InvarGenT.Indexed InvarGenT.Linear.Presburger
variable {A X : Type} [DecidableEq X]

def term (xs : List X) : Expr A X → Indexed.Num
  | [] => .lit (0 : Int)
  | .inl _ :: w => .app Op.add (.lit (1 : Int)) (term xs w)
  | .inr x :: w => .app Op.add (.var (xs.idxOf x)) (term xs w)

def equalities (xs : List X) : System A X → Indexed.F
  | [] => .top
  | (u,v) :: s => .and (.atom (Symbolic.SortModel.Test.eq (term xs u) (term xs v)))
      (equalities xs s)

def bounds (xs : List X) : List X → Indexed.F
  | [] => .top
  | x :: t => .and (.atom (Symbolic.SortModel.Test.le (M := integers)
      (.lit (0 : Int)) (.var (xs.idxOf x)))) (bounds xs t)

def formula (s : System A X) : Indexed.F :=
  let xs := support s
  .and (bounds xs xs) (equalities xs s)

theorem fragment (s : System A X) : supported (formula s) := by
  let xs := support s
  have lin (w : Expr A X) : linear (term xs w) := by
    induction w with
    | nil => rfl
    | cons z w ih => cases z <;> simp [term,linear,ih]
  have safe : ∀ t, supported (bounds xs t) := by
    intro t
    induction t with
    | nil => rfl
    | cons x t ih => exact (Bool.and_eq_true ..).mpr ⟨rfl,ih⟩
  refine (Bool.and_eq_true ..).mpr ⟨safe xs,?_⟩
  change supported (equalities xs s) = true
  clear safe
  generalize xs = ys at lin ⊢
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨u,v⟩ := p
    exact (Bool.and_eq_true ..).mpr ⟨(Bool.and_eq_true ..).mpr ⟨lin u,lin v⟩,ih⟩

theorem bounds_iff (xs ys : List X) (ρ : Val) :
    valid ρ (bounds xs ys) ↔ ∀ x ∈ ys, 0 ≤ ρ (xs.idxOf x) := by
  induction ys with
  | nil => simp [valid,bounds]
  | cons x ys ih =>
    rw [List.forall_mem_cons,← ih]
    rfl

theorem equalities_iff (xs : List X) (s : System A X) (ρ : Val) :
    valid ρ (equalities xs s) ↔
      ∀ p ∈ s, val ρ (term xs p.1) = val ρ (term xs p.2) := by
  induction s with
  | nil => simp [valid,equalities]
  | cons p s ih =>
    obtain ⟨u,v⟩ := p
    rw [List.forall_mem_cons,← ih]
    rfl

theorem value {xs : List X} {ρ : Val} {l : X → Nat} {w : Expr A X}
    (reads : ∀ x, Sum.inr x ∈ w → ρ (xs.idxOf x) = l x) :
    val ρ (term xs w) = length l w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    have tail := ih (fun x h => reads x (.tail _ h))
    cases z with
    | inl a =>
      change (1 : Int) + val ρ (term xs w) = ↑(1 + length l w)
      rw [tail]; simp
    | inr x =>
      change ρ (xs.idxOf x) + val ρ (term xs w) = ↑(l x + length l w)
      rw [tail,reads x (.head _)]; simp

theorem exact_formula {s : System A X} {ρ : Val} {l : X → Nat}
    (agrees : ∀ x ∈ support s, ρ ((support s).idxOf x) = l x) :
    valid ρ (formula s) ↔ Balanced s l := by
  have lower : valid ρ (bounds (support s) (support s)) := by
    apply (bounds_iff ..).mpr
    intro x m
    rw [agrees x m]
    exact Int.ofNat_nonneg _
  change (valid ρ (bounds _ _) ∧ valid ρ (equalities _ _)) ↔ _
  rw [and_iff_right lower,equalities_iff,Balanced]
  refine forall_congr' fun p => forall_congr' fun m => ?_
  rw [value (l := l) (w := p.1) (fun x h =>
        agrees x (mem_collect.mpr (List.mem_flatMap.mpr ⟨_,m,List.mem_append_left _ h⟩))),
      value (l := l) (w := p.2) (fun x h =>
        agrees x (mem_collect.mpr (List.mem_flatMap.mpr ⟨_,m,List.mem_append_right _ h⟩)))]
  exact Int.ofNat_inj

theorem decode_model {s : System A X} {ρ : Val} (ok : valid ρ (formula s)) :
    Balanced s (read (support s) ρ) := by
  have nn : Nonneg (support s) ρ := (bounds_iff ..).mp ok.1
  exact (exact_formula (s := s) (ρ := ρ) (l := read (support s) ρ)
    (fun _ h => (read_nonneg nn h).symm)).mp ok

theorem model_iff (s : System A X) :
    (∃ ρ, valid ρ (formula s)) ↔ ∃ l, Balanced s l := by
  constructor
  · rintro ⟨ρ,ok⟩
    exact ⟨_,decode_model ok⟩
  · rintro ⟨l,ok⟩
    exact ⟨valuation (support s) l,
      (exact_formula (s := s) (l := l) (fun _ h => index_value h l)).mpr ok⟩

end JCA.Unary
