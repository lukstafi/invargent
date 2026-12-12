import InvarGenT.Rational.Named

namespace InvarGenT.Rational
open Symbolic (write Outside)

structure Layout (Γ : Type) where
  key : Nat → Nat
  integers : Γ → Integers

def Layout.start : Layout Integers := ⟨id,id⟩

def Layout.num {Γ : Type} (d : Layout Γ) (i : Nat) : Layout Γ :=
  ⟨fun j => if i = j then 0 else d.key j + 1,d.integers⟩

def Layout.int {Γ : Type} (d : Layout Γ) (i : Nat) : Layout (Γ × Int) :=
  ⟨d.key,fun (σ,x) j => if i = j then x else d.integers σ j⟩

def Link (A : Numbers) {Γ : Type} (d : Layout Γ) (r : Nat → A.V) (σ : Γ) (ρ : Env A) :=
  r ∘ d.key = nums ρ ∧ d.integers σ = ints ρ

variable {A : Numbers} {Γ : Type}

theorem Link.num {d : Layout Γ} {r : Nat → A.V} {σ : Γ} {ρ : Env A}
    (h : Link A d r σ ρ) (i : Nat) (τ : Env A) :
    Link A (d.num i) (push (nums τ i) r) σ
      (write (L := arithmetic A) [(Ref.num i).code] ρ τ) := by
  constructor
  · funext j
    have eq : r (d.key j) = nums ρ j := congrFun h.1 j
    by_cases same : i = j
    · subst j; simp [Function.comp,nums,Layout.num,push]
    · have ne : (Ref.num j).code ≠ (Ref.num i).code := by simp only [Ref.code]; omega
      simp [nums,Layout.num,same,push,eq,ne,write]
  · rw [show (d.num i).integers = d.integers from rfl,h.2]
    funext j
    have ne : (Ref.int j).code ≠ (Ref.num i).code := by simp only [Ref.code]; omega
    simp [ints,write,ne]

theorem Link.int {d : Layout Γ} {r : Nat → A.V} {σ : Γ} {ρ : Env A}
    (h : Link A d r σ ρ) (i : Nat) (τ : Env A) :
    Link A (d.int i) r (σ,ints τ i)
      (write (L := arithmetic A) [(Ref.int i).code] ρ τ) := by
  constructor
  · rw [show (d.int i).key = d.key from rfl,h.1]
    funext j
    have ne : (Ref.num j).code ≠ (Ref.int i).code := by simp only [Ref.code]; omega
    simp [nums,write,ne]
  · funext j
    by_cases same : i = j
    · subst j; simp [Layout.int,ints]
    · have ne : (Ref.int j).code ≠ (Ref.int i).code := by simp only [Ref.code]; omega
      simp [Layout.int,ints,same,h.2,write,ne]

/-- A translation is reusable under any stack of integer binders. -/
abbrev Code := (Γ : Type) → Layout Γ → Query Γ

def Means (A : Numbers) (f : Code) (P : Env A → Prop) :=
  ∀ {Γ : Type} (d : Layout Γ) (r : Nat → A.V) (σ : Γ) (ρ : Env A),
    Link A d r σ ρ → ((f Γ d).holds A r σ ↔ P ρ)

def bind (x : Nat) (f : Code) : Code :=
  fun Γ d =>
    if x % 2 = 0 then .someNum (f Γ (d.num (x/2)))
    else .someShared (f (Γ × Int) (d.int (x/2)))

theorem bind_iff {f : Code} {P : Env A → Prop} (ok : Means A f P) (x : Nat) :
    Means A (bind x f) (fun ρ => ∃ τ, P (write (L := arithmetic A) [x] ρ τ)) := by
  intro Γ d r σ ρ link
  unfold bind
  split
  · rename_i even
    have eq : x = (Ref.num (x/2)).code := by simp only [Ref.code]; omega
    rw [Query.holds]
    constructor
    · rintro ⟨v,h⟩
      let τ : Env A := fun _ => (v,0)
      refine ⟨τ,?_⟩
      rw [eq]
      exact (ok _ _ _ _ (link.num _ τ)).mp h
    · rintro ⟨τ,h⟩
      rw [eq] at h
      exact ⟨_,(ok _ _ _ _ (link.num _ τ)).mpr h⟩
  · rename_i odd
    have eq : x = (Ref.int (x/2)).code := by simp only [Ref.code]; omega
    rw [Query.holds]
    constructor
    · rintro ⟨v,h⟩
      let τ : Env A := fun _ => (A.cast 0,v)
      refine ⟨τ,?_⟩
      rw [eq]
      exact (ok _ _ _ _ (link.int _ τ)).mp h
    · rintro ⟨τ,h⟩
      rw [eq] at h
      exact ⟨_,(ok _ _ _ _ (link.int _ τ)).mpr h⟩

end InvarGenT.Rational

namespace InvarGenT.Rational
open Symbolic (write Outside)
variable {A : Numbers}

def block (xs : List Nat) (f : Code) := xs.foldr bind f

private theorem grouped {P : Env A → Prop} (x : Nat) (xs : List Nat) (ρ : Env A) :
    (∃ τ υ, P (write (L := arithmetic A) xs (write [x] ρ τ) υ)) ↔
      ∃ σ, P (write (L := arithmetic A) (x :: xs) ρ σ) := by
  constructor
  · rintro ⟨τ,υ,h⟩
    let σ := write (L := arithmetic A) xs (write [x] ρ τ) υ
    have eq : Outside (L := arithmetic A) (x :: xs) ρ σ := by
      intro y m
      have ne : y ≠ x := fun e => m (by simp [e])
      have nm : y ∉ xs := fun n => m (.tail _ n)
      simp [σ,write,nm,ne]
    exact ⟨σ,by rw [eq.restore]; exact h⟩
  · rintro ⟨σ,h⟩
    refine ⟨σ,σ,?_⟩
    have eq : write (L := arithmetic A) xs (write [x] ρ σ) σ = write (x :: xs) ρ σ := by
      funext y
      by_cases m : y ∈ xs <;> simp [write,m]
    rwa [eq]

theorem block_iff {f : Code} {P : Env A → Prop} (ok : Means A f P) (xs : List Nat) :
    Means A (block xs f) (fun ρ => ∃ τ, P (write (L := arithmetic A) xs ρ τ)) := by
  induction xs with
  | nil =>
    intro Γ d r σ ρ link
    have empty (τ : Env A) : write (L := arithmetic A) [] ρ τ = ρ := by
      funext i; simp [write]
    simp only [empty]
    exact (ok _ _ _ _ link).trans ⟨fun h => ⟨ρ,h⟩,fun ⟨_,h⟩ => h⟩
  | cons x xs ih =>
    intro Γ d r σ ρ link
    exact (bind_iff ih x _ _ _ _ link).trans (grouped x xs ρ)

def negate (f : Code) : Code := fun Γ d => .neg (f Γ d)

theorem Means.negate {f : Code} {P : Env A → Prop} (ok : Means A f P) :
    Means A (negate f) (fun ρ => ¬ P ρ) :=
  fun d r σ ρ link => not_congr (ok d r σ ρ link)

theorem all_iff {f : Code} {P : Env A → Prop} (ok : Means A f P) (xs : List Nat) :
    Means A (negate (block xs (negate f)))
      (fun ρ => ∀ τ, P (write (L := arithmetic A) xs ρ τ)) := by
  intro Γ d r σ ρ link
  exact (Means.negate (block_iff ok.negate xs) d r σ ρ link).trans (by simp)

end InvarGenT.Rational
