import InvarGenT.Progress.Capture
import InvarGenT.Progress.Evidence

namespace InvarGenT.Progress
open Runtime

/-- Numeric guard fragment whose values follow from the pattern's own
    bindings. A free name in the surrounding store makes this test fail. -/
def number (Δ : Bindings) : Expr → Option Int
  | .lit n => some n
  | .var x =>
    match Δ.lookup x with
    | some (.int n) => some n
    | _ => none
  | .add a b => do
    let m ← number Δ a
    let n ← number Δ b
    pure (m+n)
  | .scale c a => do
    let n ← number Δ a
    pure (c*n)
  | _ => none

inductive Computes (Δ : Bindings) : Expr → Int → Prop where
  | lit (m) : Computes Δ (.lit m) m
  | var {x m} : Δ.lookup x = some (.int m) → Computes Δ (.var x) m
  | add {a b m n} : Computes Δ a m → Computes Δ b n → Computes Δ (.add a b) (m+n)
  | scale {a m} (k : Int) : Computes Δ a m → Computes Δ (.scale k a) (k*m)

variable {Δ : Bindings}

theorem computes_iff {e m} : number Δ e = some m ↔ Computes Δ e m := by
  constructor
  · induction e generalizing m with
    | lit => intro eq; cases eq; exact .lit _
    | var x =>
      rw [number]
      split
      · rename_i eq
        intro h; cases h; exact .var eq
      · nofun
    | add a b l r =>
      intro eq
      rw [number] at eq
      obtain ⟨_,x,h⟩ := Option.bind_eq_some.mp eq
      obtain ⟨_,y,h⟩ := Option.bind_eq_some.mp h
      cases h
      exact .add (l x) (r y)
    | scale c a ih =>
      intro eq
      rw [number] at eq
      obtain ⟨_,x,h⟩ := Option.bind_eq_some.mp eq
      cases h
      exact .scale c (ih x)
    | _ => nofun
  · intro h
    induction h with
    | lit => rfl
    | var eq => simp [number,eq]
    | add _ _ l r => simp [number,l,r]
    | scale _ _ ih => simp [number,ih]

variable {V : Type} {heap : Heap V} {calls : Calls V} {mode : Mode}
    {inv : Invariant} {ext : External} {vs : Locals V}

theorem read_binding {x m} (h : Δ.lookup x = some (.int m))
    (env : Aligned (HasAt mode inv ext heap) vs Δ) (ρ : Store V) :
    heap (ρ.extend vs x) = .integer m := by
  rcases env.lookup x with ⟨_,no⟩|⟨_,_,found,ty,ok⟩
  · rw [no] at h
    contradiction
  · cases Option.some.inj (ty.symm.trans h)
    simpa only [Store.extend,found,Option.getD] using ok.integer

theorem Computes.exact {e m v} {ρ : Store V} (h : Computes Δ e m)
    (env : Aligned (HasAt mode inv ext heap) vs Δ)
    (ev : Eval heap calls (ρ.extend vs) e v) : heap v = .integer m := by
  induction h generalizing v with
  | lit => cases ev; assumption
  | var eq => cases ev; exact read_binding eq env ρ
  | add _ _ l r =>
    cases ev with
    | add el er hl hr eq =>
      rw [Node.integer.inj (hl.symm.trans (l el)),Node.integer.inj (hr.symm.trans (r er))] at eq
      exact eq
  | scale _ _ ih =>
    cases ev with
    | scale el hl eq =>
      rw [Node.integer.inj (hl.symm.trans (ih el))] at eq
      exact eq

theorem Computes.realized {M : Machine V} {s : Scope} (mem : M.Storage s)
    {e m} (h : Computes Δ e m)
    (env : Aligned (HasAt mode inv ext M.heap) vs Δ) (ρ : Store V) :
    ∃ v, Eval M.heap M.calls (ρ.extend vs) e v ∧ M.heap v = .integer m := by
  induction h with
  | lit m => exact ⟨_,.lit (mem.integer m),mem.integer m⟩
  | var eq => exact ⟨_,.var _,read_binding eq env ρ⟩
  | add _ _ l r =>
    obtain ⟨_,el,hl⟩ := l
    obtain ⟨_,er,hr⟩ := r
    exact ⟨_,.add el er hl hr (mem.integer _),mem.integer _⟩
  | scale _ _ ih =>
    obtain ⟨_,el,hl⟩ := ih
    exact ⟨_,.scale el hl (mem.integer _),mem.integer _⟩

end InvarGenT.Progress
