import InvarGenT.Symbolic.Binding

namespace InvarGenT.Symbolic
open Form
variable {L : Language}

namespace Binding
variable (b : Binding L)

def Clear (xs : List Name) :=
  b.name ∉ xs ∧ ∀ y ∈ b.reads, y ∉ xs

theorem commutes {xs : List Name} (clear : b.Clear xs)
    (w : L.World) (ρ τ : Values L) :
    b.put w (write xs ρ τ) = write xs (b.put w ρ) τ := by
  have same := b.depends w (write xs ρ τ) ρ (fun y m => write_out _ _ (clear.2 y m))
  rw [put,same,set_write _ _ clear.1]; rfl

theorem pinned (acyclic : b.name ∉ b.reads) (p : Form L) (w : L.World) (ρ : Values L) :
    Holds w ρ (.all [b.name] (.imp [b.equation] p)) ↔ Holds w (b.put w ρ) p := by
  simp only [holds_all,holds_imp,atoms,List.forall_mem_singleton]
  constructor
  · intro h
    have same : write [b.name] ρ (b.put w ρ) = b.put w ρ := by
      apply Outside.restore
      intro x hx
      exact set_away _ _ (fun e => hx (by simp [e]))
    specialize h (b.put w ρ)
    rw [same] at h
    exact h (b.satisfied acyclic w ρ)
  · intro h τ eq
    have same : write [b.name] ρ τ = b.put w ρ := by
      rw [write_cons] at eq ⊢
      have no : write [] ρ τ = ρ := by funext; simp [write]
      rw [no,b.defines,set_here,b.ignores acyclic] at eq
      rw [no,eq]; rfl
    rwa [same]

/-- If the definition uses another residual witness, exchanging this
    universal and the residual existential could change the answer. -/
theorem hoist {xs : List Name} (clear : b.Clear xs) (acyclic : b.name ∉ b.reads)
    (p : Form L) (w : L.World) (ρ : Values L) :
    Holds w ρ (.ex (b.name :: xs) (.and (.atom b.equation) p)) ↔
      Holds w ρ (.all [b.name] (.imp [b.equation] (.ex xs p))) := by
  rw [b.solve clear.1 acyclic,b.pinned acyclic,holds_ex]
  exact exists_congr fun τ => by rw [b.commutes clear]

end Binding

abbrev names (bs : List (Binding L)) := bs.map Binding.name
abbrev equations (bs : List (Binding L)) := bs.map Binding.equation

def block (bs : List (Binding L)) (p : Form L) :=
  bs.foldr (fun b q => .and (.atom b.equation) q) p

/-- Later equations may read earlier solutions. -/
def Ordered (xs : List Name) : List (Binding L) → Prop
  | [] => True
  | b :: bs => b.name ∉ b.reads ∧ b.Clear (names bs ++ xs) ∧ Ordered xs bs

theorem hoist_block {xs : List Name} {bs : List (Binding L)} (ok : Ordered xs bs)
    (p : Form L) (w : L.World) (ρ : Values L) :
    Holds w ρ (.ex (names bs ++ xs) (block bs p)) ↔
      Holds w ρ (.all (names bs) (.imp (equations bs) (.ex xs p))) := by
  induction bs generalizing ρ with
  | nil =>
    have no (τ : Values L) : write [] ρ τ = ρ := by funext; simp [write]
    simp [names,block,equations,atoms,no]
    exact ⟨fun h => fun _ => h,fun h => h L.base⟩
  | cons b bs ih =>
    obtain ⟨acyclic,clear,tail⟩ := ok
    change Holds w ρ (.ex (b.name :: (names bs ++ xs))
      (.and (.atom b.equation) (block bs p))) ↔ _
    rw [b.hoist clear acyclic,b.pinned acyclic,ih tail]
    have sep : b.Clear (names bs) := ⟨fun m => clear.1 (List.mem_append_left _ m),
      fun y m n => clear.2 y m (List.mem_append_left _ n)⟩
    change _ ↔ Holds w ρ (.all (b.name :: names bs)
      (.imp (b.equation :: equations bs) (.ex xs p)))
    simp only [holds_all,holds_imp,atoms,List.forall_mem_cons,and_imp]
    constructor
    · intro h τ eq
      rw [write_cons] at eq ⊢
      rw [b.defines,set_here,b.ignores acyclic] at eq
      rw [eq,← Binding.put,b.commutes sep]
      exact h τ
    · intro h τ
      let σ := b.put w (write (names bs) ρ τ)
      have same : write (b.name :: names bs) ρ σ = σ := by
        apply Outside.restore
        intro x nx
        obtain ⟨ne,nm⟩ := not_or.mp (mt List.mem_cons.mpr nx)
        exact (set_away _ _ ne).trans (write_out _ _ nm)
      specialize h σ
      rw [same] at h
      rw [← b.commutes sep]
      exact h (b.satisfied acyclic _ _)

end InvarGenT.Symbolic
