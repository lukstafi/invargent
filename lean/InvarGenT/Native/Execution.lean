import InvarGenT.Native.Shadow

namespace InvarGenT.Native
open Runtime
variable {V : Type}

/-- A finite execution on signed words. Only addition and scaling
    round their results. Literals and the heap are taken as supplied.
    Primitive behavior is specified separately by calls. -/
inductive Run (s : Config) (heap : Heap V) (calls : Calls V) : Store V → Expr → V → Prop where
  | var {ρ} (x) : Run s heap calls ρ (.var x) (ρ x)
  | lit {ρ v n} : heap v = .integer n → Run s heap calls ρ (.lit n) v
  | add {ρ a b u v w m n} :
      Run s heap calls ρ a u → Run s heap calls ρ b v →
      heap u = .integer m → heap v = .integer n → s.Permits (m+n) →
      heap w = .integer (wrap s.w (m+n)) → Run s heap calls ρ (.add a b) w
  | scale {ρ a u v m k} :
      Run s heap calls ρ a u → heap u = .integer m → s.Permits (k*m) →
      heap v = .integer (wrap s.w (k*m)) → Run s heap calls ρ (.scale k a) v
  | block {ρ v} {k : Ctor} {args : Fin k.arity → Expr} {ws : Fin k.arity → V} :
      (∀ i, Run s heap calls ρ (args i) (ws i)) → heap v = .block k ws →
      Run s heap calls ρ (.ctor k args) v
  | closure {ρ v n} {p : Fin n → Pat} {m : Fin n → Nat}
      {l r : (i : Fin n) → Fin (m i) → Expr} {e : Fin n → Expr} :
      heap v = .closure ρ (.abs p m l r e) → Run s heap calls ρ (.abs p m l r e) v
  | call {ρ f a fn arg x v} :
      Run s heap calls ρ f fn → Run s heap calls ρ a arg → heap fn = .primitive x →
      calls x arg v → Run s heap calls ρ (.app f a) v
  | apply {ρ f a fn arg saved n} {p : Fin n → Pat} {m : Fin n → Nat}
      {l r : (i : Fin n) → Fin (m i) → Expr} {e : Fin n → Expr}
      (i : Fin n) {vs v} {u w : Fin (m i) → V} {a₁ a₂ : Fin (m i) → Int} :
      Run s heap calls ρ f fn → Run s heap calls ρ a arg →
      heap fn = .closure saved (.abs p m l r e) → Matches heap (p i) arg vs →
      (∀ j, Run s heap calls (saved.extend vs) (l i j) (u j)) →
      (∀ j, Run s heap calls (saved.extend vs) (r i j) (w j)) →
      (∀ j, heap (u j) = .integer (a₁ j) ∧ heap (w j) = .integer (a₂ j) ∧ a₁ j ≤ a₂ j) →
      Run s heap calls (saved.extend vs) (e i) v → Run s heap calls ρ (.app f a) v
  | assertLe {ρ a b e u v w m n} :
      Run s heap calls ρ a u → Run s heap calls ρ b v →
      heap u = .integer m → heap v = .integer n → m ≤ n →
      Run s heap calls ρ e w → Run s heap calls ρ (.assertLe a b e) w
  | assertEq {ρ a b e u v w} :
      Run s heap calls ρ a u → Run s heap calls ρ b v →
      Run s heap calls ρ e w → Run s heap calls ρ (.assertEq a b e) w
  | letIn {ρ p a e u vs v} :
      Run s heap calls ρ a u → Matches heap p u vs →
      Run s heap calls (ρ.extend vs) e v → Run s heap calls ρ (.letIn p a e) v
  | letRec {ρ x σ rhs e u v} :
      Build heap (ρ.push x u) rhs u → Run s heap calls (ρ.push x u) e v →
      Run s heap calls ρ (.letRec x σ rhs e) v

/-- In the uninstrumented case the prefix assumption alone suffices. -/
theorem Run.clean {w : Nat} {heap : Heap V} {calls : Calls V} {ρ e v}
    (run : Run ⟨w,false⟩ heap calls ρ e v) : Eval heap calls ρ e v := by
  induction run with
  | var x => exact .var x
  | lit h => exact .lit h
  | add _ _ l r ok h il ir =>
    rw [Config.exact_result ok (by intro h; cases h)] at h
    exact .add il ir l r h
  | scale _ m ok h ih =>
    rw [Config.exact_result ok (by intro h; cases h)] at h
    exact .scale ih m h
  | block _ h ih => exact .block ih h
  | closure h => exact .closure h
  | call _ _ h k il ir => exact .call il ir h k
  | apply i _ _ h m _ _ g _ f a l r b => exact .apply i f a h m l r g b
  | assertLe _ _ h k le _ l r b => exact .assertLe l r h k le b
  | assertEq _ _ _ l r b => exact .assertEq l r b
  | letIn _ m _ l r => exact .letIn l m r
  | letRec b _ ih => exact .letRec b ih

/-- The representation premise for a machine heap. -/
def Represented (w : Nat) (heap : Heap V) :=
  ∀ v n, heap v = .integer n → Fits w n

theorem exact_iff {w : Nat} {heap : Heap V} {calls : Calls V} {ρ e v}
    (ok : Represented w heap) : Run ⟨w,false⟩ heap calls ρ e v ↔ Eval heap calls ρ e v := by
  refine ⟨Run.clean, fun run => ?_⟩
  induction run with
  | var x => exact .var x
  | lit h => exact .lit h
  | add _ _ l r h il ir =>
    exact .add il ir l r (Or.inr (ok _ _ h)) (by rw [wrap_iff.mpr (ok _ _ h), h])
  | scale _ m h ih =>
    exact .scale ih m (Or.inr (ok _ _ h)) (by rw [wrap_iff.mpr (ok _ _ h), h])
  | block _ h ih => exact .block ih h
  | closure h => exact .closure h
  | call _ _ h k il ir => exact .call il ir h k
  | apply i _ _ h m _ _ g _ f a l r b => exact .apply i f a h m l r g b
  | assertLe _ _ h k le _ l r b => exact .assertLe l r h k le b
  | assertEq _ _ _ l r b => exact .assertEq l r b
  | letIn _ m _ l r => exact .letIn l m r
  | letRec b _ ih => exact .letRec b ih

end InvarGenT.Native
