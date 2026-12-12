import Std

namespace JCA.Unary
variable {A X : Type}

/-- A word contains letters on the left and unknowns on the right. -/
abbrev Expr (A X : Type) := List (A ⊕ X)
abbrev System (A X : Type) := List (Expr A X × Expr A X)

def expand (σ : X → List A) (w : Expr A X) :=
  w.flatMap (Sum.elim (fun a => [a]) σ)

def Solves (s : System A X) (σ : X → List A) :=
  ∀ p ∈ s, expand σ p.1 = expand σ p.2

def Sat (s : System A X) := ∃ σ, Solves s σ

def length (l : X → Nat) : Expr A X → Nat
  | [] => 0
  | .inl _ :: w => 1 + length l w
  | .inr x :: w => l x + length l w

def Balanced (s : System A X) (l : X → Nat) :=
  ∀ p ∈ s, length l p.1 = length l p.2

theorem length_expand (σ : X → List A) (w : Expr A X) :
    (expand σ w).length = length (fun x => (σ x).length) w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [expand,length,← ih] at * <;> omega

theorem balanced {s : System A X} {σ} (ok : Solves s σ) :
    Balanced s (fun x => (σ x).length) := by
  intro p m
  rw [← length_expand,← length_expand,ok p m]

theorem solves_iff [Subsingleton A] (s : System A X) (σ : X → List A) :
    Solves s σ ↔ Balanced s (fun x => (σ x).length) := by
  refine ⟨balanced,fun h p m => List.ext_getElem ?_ (fun _ _ _ => Subsingleton.elim _ _)⟩
  rw [length_expand,length_expand,h p m]

def words (a : A) (l : X → Nat) (x : X) := List.replicate (l x) a

theorem words_iff [Subsingleton A] (a : A) (s : System A X) (l : X → Nat) :
    Solves s (words a l) ↔ Balanced s l := by
  simp [solves_iff,words]

theorem sat_lengths_iff [Subsingleton A] (a : A) (s : System A X) :
    Sat s ↔ ∃ l, Balanced s l := by
  constructor
  · rintro ⟨σ,h⟩
    exact ⟨_,balanced h⟩
  · rintro ⟨l,h⟩
    exact ⟨_,(words_iff a s l).mpr h⟩

/-- Look for a letter in the input instead of requiring a default
    element of A. Without literals, every equation admits empty words. -/
def symbols (s : System A X) := s.flatMap fun p => p.1 ++ p.2

def letter : A ⊕ X → Option A
  | .inl a => some a
  | .inr _ => none

def first (s : System A X) : Option A := ((symbols s).filterMap letter).head?

theorem no_literals {s : System A X} (empty : first s = none) :
    Solves s (fun _ => []) := by
  have none : (symbols s).filterMap letter = [] := List.head?_eq_none_iff.mp empty
  have nil (w : Expr A X) (h : ∀ sym ∈ w, sym ∈ symbols s) : expand (fun _ => []) w = [] := by
    induction w with
    | nil => rfl
    | cons sym w ih =>
      cases sym with
      | inl a =>
        have bad : a ∈ (symbols s).filterMap letter :=
          List.mem_filterMap.mpr ⟨_,h _ (.head _),rfl⟩
        rw [none] at bad
        contradiction
      | inr x => exact ih (fun v m => h v (.tail _ m))
  intro p m
  rw [nil p.1 (fun _ h => List.mem_flatMap.mpr ⟨_,m,List.mem_append_left _ h⟩),
      nil p.2 (fun _ h => List.mem_flatMap.mpr ⟨_,m,List.mem_append_right _ h⟩)]

end JCA.Unary
