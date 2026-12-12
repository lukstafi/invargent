import InvarGenT.Native.Bounds

namespace InvarGenT.Native.Config
open Runtime

variable {V : Type} {heap : Heap V}

/-- The checker sees annotated closure bodies. The runtime heap keeps
    the original bodies, at the same addresses with the same stores. -/
def node (s : Config) : Node V → Node V
  | .closure ρ f => .closure ρ (s.shadow f)
  | x => x

def view (s : Config) (heap : Heap V) : Heap V := fun v => s.node (heap v)

@[simp] theorem no_view (w : Nat) (heap : Heap V) : (Config.mk w false).view heap = heap := by
  funext v
  unfold view
  cases heap v <;> simp [node]

theorem integer (s : Config) {v : V} {n : Int} (h : heap v = .integer n) :
    s.view heap v = .integer n := by rw [view,h]; rfl

theorem primitive (s : Config) {v : V} {x : Name} (h : heap v = .primitive x) :
    s.view heap v = .primitive x := by rw [view,h]; rfl

theorem block (s : Config) {v : V} {k : Ctor} {fields : Fin k.arity → V}
    (h : heap v = .block k fields) : s.view heap v = .block k fields := by rw [view,h]; rfl

theorem closure (s : Config) {v : V} {ρ f} (h : heap v = .closure ρ f) :
    s.view heap v = .closure ρ (s.shadow f) := by rw [view,h]; rfl

theorem coverage (s : Config) {declared : Ctor → Prop} (ok : Covered heap declared) :
    Covered (s.view heap) declared := by
  intro v k fields h
  unfold view at h
  cases e : heap v <;> rw [e] at h <;> cases h
  exact ok _ _ _ e

theorem build (s : Config) {ρ e v} (b : Build heap ρ e v) :
    Build (s.view heap) ρ (s.shadow e) v := by
  induction b with
  | var x => exact .var x
  | lit h => exact .lit (s.integer h)
  | block h _ ih => exact .block (s.block h) ih
  | closure h => exact .closure (s.closure h)

theorem matched (s : Config) {p v vs} (m : Matches heap p v vs) :
    Matches (s.view heap) p v vs := by
  induction m with
  | wild v => exact .wild v
  | bind x v => exact .bind x v
  | both _ _ l r => exact .both l r
  | block h _ ih => exact .block (s.block h) ih

def item (s : Config) : Item → Item
  | .prim x σ => .prim x σ
  | .define p σ e exports => .define p σ (s.shadow e) exports
  | .recursive x σ rhs tests => .recursive x σ (s.shadow rhs) (tests.map s.shadow)

@[simp] theorem no_item (w : Nat) (i : Item) : (Config.mk w false).item i = i := by
  cases i <;> simp [item, show (Config.mk w false).shadow = id from funext (no_shadow w)]

@[simp] theorem no_items (w : Nat) (is : List Item) : is.map (Config.mk w false).item = is := by
  simp [show (Config.mk w false).item = id from funext (no_item w)]

@[simp] theorem item_env (s : Config) (i : Item) (Γ : Env) :
    (s.item i).extend Γ = i.extend Γ := by cases i <;> rfl

theorem supplies (s : Config) {inv : Invariant} {ext : External} {foreign : Name → V}
    {i : Item} (h : Supplies inv ext (s.view heap) foreign i) :
    Supplies inv ext (s.view heap) foreign (s.item i) := by
  cases i <;> exact h

end InvarGenT.Native.Config
