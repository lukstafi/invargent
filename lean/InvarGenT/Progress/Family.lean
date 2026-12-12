import InvarGenT.Progress.Recover

namespace InvarGenT.Progress.Screen.Cases
open Indexed View Runtime

variable (c : Cases) (ds : List Decl) (labels : List Nat) (tag : Nat)

/-- The conditions concern only declarations at this tag. A distinct
    syntax for an extensionally equal constructor can defeat recognition. -/
structure Decides : Prop where
  named : ∀ d ∈ ds, d.tag = tag → ∀ i, recognizes d (c.arms i)
  linear : ∀ d ∈ ds, d.tag = tag →
    Linear.Presburger.supported (goal (premise labels d) (c.rows (.block d)))

/-- Only the field types consistent with all premises need inhabitants. -/
def Sufficient (possible : Ty → Prop) :=
  ∀ d ∈ ds, d.tag = tag → ∀ ρ, allHold ρ (premise labels d) →
    ∀ i, possible ((d.field i).eval ρ)

theorem enough : Sufficient ds labels tag (invariant labels) := by
  intro d _ _ ρ pre i
  apply (bounds_iff ..).mp
  apply (all_heads ..).mp ((all_append ..).mp pre).2
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

variable {c ds labels tag}

theorem family_complete {possible} (criterion : c.Decides ds labels tag)
    (live : Sufficient ds labels tag possible)
    (all : ∀ n, c.matrix.covers (declared ds) possible 1 (.data tag [] [n])) :
    c.family ds labels tag := by
  apply List.all_eq_true.mpr
  intro d member
  by_cases same : d.tag = tag
  · apply (Bool.or_eq_true ..).mpr
    right
    apply (verify_iff (criterion.linear d member same)).mpr
    intro ρ pre
    apply recover_row (criterion.named d member same)
    have ok := all (val ρ d.result)
    rw [← same] at ok
    exact ok _ (.block (k := d.ctor) _ ρ ⟨d,member,rfl⟩ ⟨rfl,((all_append ..).mp pre).1⟩
      fun i => .stop (live d member same ρ pre i))
  · simp [same]

theorem family_iff (criterion : c.Decides ds labels tag) :
    c.family ds labels tag ↔
      ∀ n, c.matrix.covers (declared ds) (invariant labels) 1 (.data tag [] [n]) :=
  ⟨fun h => c.family_sound h,family_complete criterion (enough ds labels tag)⟩

theorem depth (c : Cases) (i) : FitsDepth 1 (c.matrix.p i) := by
  change FitsDepth 1 (c.arms i).erase
  cases c.arms i with
  | wild => exact .wild
  | bind => exact .bind
  | unpack => exact .block (fun _ => .bind)

variable {V : Type} {M : Machine V} {s : Scope}
  {mode : Mode} {inv : Invariant} {ext : External}

/-- For complete field bounds, the family test decides coverage of
    actual heap inputs at every index. A single failed check yields
    an input blocked for every choice of captured environment. -/
theorem miss (criterion : c.Decides ds labels tag)
    (mem : M.Storage s) (reg : s.ctor = declared ds)
    (live : Sufficient ds labels tag (Live (HasAt mode inv ext M.heap)))
    (guards : ∀ n, c.matrix.arithmetic s.ctor (Live (HasAt mode inv ext M.heap)) 1
      (.data tag [] [n]))
    (no : c.family ds labels tag = false) :
    ∃ n v, HasAt mode inv ext M.heap v (.data tag [] [n]) ∧
      ∀ ρ, c.matrix.stuck M.heap M.calls ρ v := by
  classical
  have bad : ¬ ∀ n, c.matrix.covers s.ctor (Live (HasAt mode inv ext M.heap)) 1
      (.data tag [] [n]) := by
    rw [reg]
    intro h
    rw [family_complete criterion live h] at no
    contradiction
  obtain ⟨n,h⟩ := Classical.not_forall.mp bad
  exact ⟨n,Matrix.counterexample mem c.depth (guards n) h⟩

theorem real_iff (criterion : c.Decides ds labels tag)
    (mem : M.Storage s) (reg : s.ctor = declared ds)
    (may : ∀ v t, HasAt mode inv ext M.heap v t → invariant labels t)
    (live : Sufficient ds labels tag (Live (HasAt mode inv ext M.heap)))
    (guards : ∀ n, c.matrix.arithmetic s.ctor (Live (HasAt mode inv ext M.heap)) 1
      (.data tag [] [n])) (ρ : Store V) :
    c.family ds labels tag ↔
      ∀ n v, HasAt mode inv ext M.heap v (.data tag [] [n]) →
        ¬ c.matrix.stuck M.heap M.calls ρ v := by
  constructor
  · intro ok n v typed
    have covered := c.family_sound ok n
    rw [← reg] at covered
    exact covered.enabled mem.known may typed ρ
  · intro ok
    cases h : c.family ds labels tag with
    | true => rfl
    | false =>
      obtain ⟨n,v,typed,blocked⟩ := miss criterion mem reg live guards h
      exact (ok n v typed (blocked ρ)).elim

end InvarGenT.Progress.Screen.Cases
