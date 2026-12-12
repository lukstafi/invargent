import JCA.Branching.Frames

namespace JCA.Branching
open Pattern

variable {S T X I : Type} {r : S → Nat} {k : T → Nat}

def Rooted (p : Pattern r X) := ∃ s args, p = .node s args

theorem Rooted.shrinks {p : Pattern r X} (h : Rooted p) {x : X} (occ : occurs x p)
    (ω : X → Tree r) : (ω x).nodes < (p.eval ω).nodes := by
  obtain ⟨s,args,rfl⟩ := h
  obtain ⟨i,hi⟩ := occ
  exact Nat.lt_of_le_of_lt (occurs_size hi ω)
    (Tree.smaller (g := s) (fun j => (args j).eval ω) i)

theorem Rooted.sub {p : Pattern r X} (h : Rooted p) (σ : X → Pattern r I) : Rooted (p.sub σ) := by
  obtain ⟨s,args,rfl⟩ := h
  exact ⟨s,_,rfl⟩

/-- A row of equations with distinct parameters on the left. Right sides
    start with constructors and may mention the left parameters. -/
structure Definitions (r : S → Nat) (I X : Type) where
  name : I → X
  unique : ∀ {i j}, name i = name j → i = j
  rhs : I → Pattern r X
  rooted : ∀ i, Rooted (rhs i)

namespace Definitions
variable (D : Definitions r I X) (F : Frames r k)

def Solves (ω : X → Tree r) := ∀ i, ω (D.name i) = (D.rhs i).eval ω

def Projected (θ : X → Tree k) := ∀ i, θ (D.name i) = (F.term (D.rhs i)).eval θ

noncomputable def rule (x : X) : Option I := by
  classical
  exact if h : ∃ i, D.name i = x then some h.choose else none

theorem rule_name (i : I) : D.rule (D.name i) = some i := by
  have h : ∃ j, D.name j = D.name i := ⟨i,rfl⟩
  simp only [rule,dif_pos h,D.unique h.choose_spec]

theorem name_rule {x : X} {i : I} (eq : D.rule x = some i) : D.name i = x := by
  unfold rule at eq
  split at eq
  · rename_i h
    rw [← Option.some.inj eq]
    exact h.choose_spec
  · contradiction

/-- Start with arbitrary lifts of the projected parameters. At every
    step, recompute just the parameters constrained by the current row. -/
noncomputable def run (init : X → Tree r) : Nat → X → Tree r
  | 0,x => init x
  | n+1,x =>
    match D.rule x with
    | none => init x
    | some i => (D.rhs i).eval (run init n)

theorem fixed_projection {θ : X → Tree k} (ok : D.Projected F θ) {init : X → Tree r}
    (lifted : ∀ x, F.tree (init x) = θ x) (n : Nat) :
    ∀ x, F.tree (D.run init n x) = θ x := by
  induction n with
  | zero => exact lifted
  | succ n ih =>
    intro x
    rw [run]
    split
    · exact lifted x
    · rename_i i rule
      rw [← F.eval_term,funext ih,← ok,D.name_rule rule]

/-- A consistency witness gives a topological order for free. Every
    dependency is a proper subtree, including through a padding field. -/
theorem lower {ω : X → Tree r} (sat : D.Solves ω) {i : I} {x : X}
    (occ : occurs x (D.rhs i)) : (ω x).nodes < (ω (D.name i)).nodes := by
  rw [sat]
  exact (D.rooted i).shrinks occ ω

theorem stable {ω : X → Tree r} (sat : D.Solves ω) (init : X → Tree r)
    (n : Nat) (x : X) (enough : (ω x).nodes ≤ n)
    (m : Nat) (later : (ω x).nodes ≤ m) :
    D.run init n x = D.run init m x := by
  have pos : 0 < (ω x).nodes := by cases ω x; simp [Tree.nodes]
  induction n generalizing x m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [run,run]
      cases eq : D.rule x with
      | none => rfl
      | some i =>
        apply congr_eval
        intro y occ
        have lt := D.lower sat occ
        rw [D.name_rule eq] at lt
        exact ih y (by omega) m (by omega) (by cases ω y; simp [Tree.nodes])

theorem lift {ω : X → Tree r} (sat : D.Solves ω)
    {θ : X → Tree k} (ok : D.Projected F θ) {init : X → Tree r}
    (lifted : ∀ x, F.tree (init x) = θ x) :
    ∃ ρ, D.Solves ρ ∧ ∀ x, F.tree (ρ x) = θ x := by
  refine ⟨fun x => D.run init (ω x).nodes x,?_,fun x => D.fixed_projection F ok lifted _ x⟩
  intro i
  let n := (ω (D.name i)).nodes
  have advance := D.stable sat init n (D.name i) (Nat.le_refl _) (n+1) (Nat.le_succ _)
  change D.run init n (D.name i) = _
  rw [advance,run,D.rule_name]
  apply congr_eval
  intro x occ
  exact D.stable sat init n x (Nat.le_of_lt (D.lower sat occ)) _ (Nat.le_refl _)

end Definitions
end JCA.Branching
