import InvarGenT.Symbolic.Language

namespace InvarGenT.Symbolic
open Form
variable {L : Language}

def set (ρ : Values L) (x : Name) (t : L.Val x) : Values L :=
  fun y => if h : y = x then h.symm ▸ t else ρ y

@[simp] theorem set_here (ρ : Values L) (x : Name) (t : L.Val x) : set ρ x t x = t := by
  simp [set]

@[simp] theorem set_away {x y : Name} (ρ : Values L) (t : L.Val x) (h : y ≠ x) :
    set ρ x t y = ρ y := by simp [set,h]

@[simp] theorem set_same (ρ : Values L) (x : Name) : set ρ x (ρ x) = ρ := by
  funext y
  by_cases h : y = x
  · subst y; simp
  · exact set_away _ _ h

theorem set_write (ρ τ : Values L) {xs : List Name} {x : Name}
    (fresh : x ∉ xs) (t : L.Val x) :
    set (write xs ρ τ) x t = write xs (set ρ x t) τ := by
  funext y
  by_cases h : y = x
  · subst y; simp [fresh]
  · simp [write,h]

theorem write_cons (ρ τ : Values L) (xs : List Name) (x : Name) :
    write (x :: xs) ρ τ = set (write xs ρ τ) x (τ x) := by
  funext y
  by_cases h : y = x
  · subst y; simp [write]
  · simp [write,h]

theorem ex_cons {x : Name} {xs : List Name} (distinct : x ∉ xs)
    (w : L.World) (ρ : Values L) (p : Form L) :
    Holds w ρ (.ex (x :: xs) p) ↔ ∃ τ t, Holds w (set (write xs ρ τ) x t) p := by
  rw [holds_ex]
  constructor
  · rintro ⟨τ,h⟩
    exact ⟨τ,τ x,write_cons ρ τ xs x ▸ h⟩
  · rintro ⟨τ,t,h⟩
    refine ⟨set τ x t,?_⟩
    have same : write xs ρ (set τ x t) = write xs ρ τ := by
      funext y
      by_cases eq : y = x
      · subst y; simp [distinct]
      · simp [write,eq]
    rwa [write_cons,same,set_here]

/-- A defining equation is total and functional in the variable it
    solves for. The occurs check is separate. -/
structure Binding (L : Language) where
  name : Name
  reads : List Name
  value : L.World → Values L → L.Val name
  depends : ∀ w ρ τ, Agree reads ρ τ → value w ρ = value w τ
  equation : L.Atom
  defines : ∀ w ρ, L.holds w ρ equation ↔ ρ name = value w ρ

namespace Binding
variable (b : Binding L)

def put (w : L.World) (ρ : Values L) := set ρ b.name (b.value w ρ)

theorem ignores (acyclic : b.name ∉ b.reads) (w : L.World)
    (ρ : Values L) (t : L.Val b.name) :
    b.value w (set ρ b.name t) = b.value w ρ := by
  apply b.depends
  intro y hy
  exact set_away _ _ (fun e => acyclic (e ▸ hy))

theorem satisfied (acyclic : b.name ∉ b.reads) (w : L.World) (ρ : Values L) :
    L.holds w (b.put w ρ) b.equation := by
  rw [b.defines,put,b.ignores acyclic,set_here]

theorem fixed {w : L.World} {ρ : Values L} (h : L.holds w ρ b.equation) :
    b.put w ρ = ρ := by rw [put,← (b.defines _ _).mp h,set_same]

/-- The right side may depend on the remaining existential variables. -/
theorem solve {xs : List Name} (distinct : b.name ∉ xs) (acyclic : b.name ∉ b.reads)
    (p : Form L) (w : L.World) (ρ : Values L) :
    Holds w ρ (.ex (b.name :: xs) (.and (.atom b.equation) p)) ↔
      ∃ τ, Holds w (b.put w (write xs ρ τ)) p := by
  rw [ex_cons distinct]
  apply exists_congr
  intro τ
  constructor
  · simp only [holds_and,holds_atom]
    rintro ⟨t,eq,h⟩
    rw [b.defines,b.ignores acyclic,set_here] at eq
    subst t; exact h
  · exact fun h => ⟨_,b.satisfied acyclic w _,h⟩

end Binding
end InvarGenT.Symbolic
