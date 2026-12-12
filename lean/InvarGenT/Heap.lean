import DatatypeInvariants
import InvarGenT.Program

/- A heap is a graph of runtime values. Addresses need not have a unique
   type. In particular a recursive address can occur at another index in
   one of its own fields. -/
namespace InvarGenT.Runtime

abbrev Store (V : Type) := Name → V
abbrev Relation (V : Type) := V → Ty → Prop
abbrev External := Name → Ty → Ty → Prop

variable {V : Type}

inductive Node (V : Type) where
  | integer (n : Int)
  | boolean (b : Bool)
  | block (k : Ctor) (fields : Fin k.arity → V)
  | closure (ρ : Store V) (fn : Expr)
  | primitive (x : Name)

abbrev Heap (V : Type) := V → Node V

def Store.push (ρ : Store V) (x : Name) (v : V) : Store V :=
  fun y => if y = x then v else ρ y

def Models (R : Relation V) (ρ : Store V) (Γ : Env) :=
  ∀ x t, Γ x t → R (ρ x) t

theorem Models.push {R : Relation V} {ρ Γ x v σ}
    (h : Models R ρ Γ) (good : ∀ t, σ t → R v t) :
    Models R (ρ.push x v) (Γ.push x σ) := by
  intro y t inst
  by_cases hx : y = x
  · subst y
    simp only [Store.push, Env.push, if_true] at *
    exact good t inst
  · simp only [Store.push, Env.push, if_neg hx] at *
    exact h y t inst

/-- One observation of a runtime object at its claimed type. -/
inductive FrameAt (mode : Mode) (inv : Invariant) (ext : External) (R : Relation V) :
    Node V → Ty → Prop where
  | integer (n) : FrameAt mode inv ext R (.integer n) (.int n)
  | boolean (b) : FrameAt mode inv ext R (.boolean b) .bool
  | block {k : Ctor} {fields : Fin k.arity → V} (a : k.Public) (b : k.Hidden) :
      k.guard a b → (∀ i, R (fields i) (k.field a b i)) →
      FrameAt mode inv ext R (.block k fields) (k.result a)
  | closure {ρ Γ c n} {p : Fin n → Pat} {m : Fin n → Nat}
      {l r : (i : Fin n) → Fin (m i) → Expr} {e : Fin n → Expr} {s t} :
      Models R ρ Γ → Judgment inv mode c Γ (.abs p m l r e) (.arr s t) →
      FrameAt mode inv ext R (.closure ρ (.abs p m l r e)) (.arr s t)
  | primitive {x s t} : ext x s t → FrameAt mode inv ext R (.primitive x) (.arr s t)

variable {mode : Mode} {inv : Invariant} {ext : External} {heap : Heap V}

theorem FrameAt.mono {R S : Relation V} (lift : ∀ v t, R v t → S v t)
    {u t} (frame : FrameAt mode inv ext R u t) : FrameAt mode inv ext S u t := by
  cases frame with
  | integer n => exact .integer n
  | boolean b => exact .boolean b
  | block a b h fields => exact .block a b h fun i => lift _ _ (fields i)
  | closure env typed => exact .closure (fun x t ht => lift _ _ (env x t ht)) typed
  | primitive h => exact .primitive h

def ConsistentAt (mode : Mode) (inv : Invariant) (ext : External) (heap : Heap V) (R : Relation V) :=
  ∀ v t, R v t → FrameAt mode inv ext R (heap v) t

/-- Greatest consistent relation, by union of all consistent relations. -/
def HasAt (mode : Mode) (inv : Invariant) (ext : External) (heap : Heap V) (v : V) (t : Ty) :=
  ∃ R, ConsistentAt mode inv ext heap R ∧ R v t

theorem HasAt.observe {v t} (h : HasAt mode inv ext heap v t) :
    FrameAt mode inv ext (HasAt mode inv ext heap) (heap v) t := by
  obtain ⟨R, ok, claim⟩ := h
  exact (ok v t claim).mono fun _ _ hv => ⟨R, ok, hv⟩

theorem HasAt.close {v t} (h : FrameAt mode inv ext (HasAt mode inv ext heap) (heap v) t) :
    HasAt mode inv ext heap v t := by
  refine ⟨fun w s => FrameAt mode inv ext (HasAt mode inv ext heap) (heap w) s, ?_, h⟩
  exact fun _ _ f => f.mono fun _ _ child => child.observe

theorem HasAt.integer {v n} (h : HasAt mode inv ext heap v (.int n)) :
    heap v = .integer n := by
  have frame := h.observe
  generalize eq : heap v = node at frame
  generalize ht : Ty.int n = t at frame
  cases frame with
  | integer => cases ht; rfl
  | @block k _ a _ _ _ =>
    obtain ⟨_, _, _, bad⟩ := k.datatype a
    rw [bad] at ht
    contradiction
  | _ => contradiction

/-- A signature lists precisely the constructors on which a round may rely.
    All non-datatype types have a leaf rule, so the rounds cannot assume
    information about a function's domain or a numeric literal. -/
inductive Rule (declared : Ctor → Prop) : Ty → List Ty → Prop where
  | integer (n) : Rule declared (.int n) []
  | boolean : Rule declared .bool []
  | arrow (s t) : Rule declared (.arr s t) []
  | block {k : Ctor} (a : k.Public) (b : k.Hidden) : declared k → k.guard a b →
      Rule declared (k.result a) (List.ofFn (k.field a b))

def Covered (heap : Heap V) (declared : Ctor → Prop) :=
  ∀ v k fields, heap v = .block k fields → declared k

theorem heap_unfolds {declared : Ctor → Prop} (coverage : Covered heap declared) :
    Unfolds (Rule declared) (HasAt mode inv ext heap) := by
  intro v t good
  have frame := good.observe
  generalize eq : heap v = node at frame
  cases frame with
  | integer => exact ⟨[], .integer _, by simp⟩
  | boolean => exact ⟨[], .boolean, by simp⟩
  | closure | primitive => exact ⟨[], .arrow _ _, by simp⟩
  | block a b guard fields =>
    refine ⟨_, .block a b (coverage v _ _ eq) guard, ?_⟩
    intro t mem
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
    exact ⟨_, fields i⟩

def AccurateAt (mode : Mode) (inv : Invariant) (ext : External) (heap : Heap V) :=
  ∀ v t, HasAt mode inv ext heap v t → inv t

theorem accurate_round {declared : Ctor → Prop} {facts : Nat → Invariant}
    (coverage : Covered heap declared) (checked : Rounds (Rule declared) facts)
    (r : Nat) : AccurateAt mode (facts r) ext heap :=
  datatype_invariants _ (heap_unfolds coverage) checked r

abbrev Frame {V : Type} := FrameAt (V := V) .single
abbrev Consistent {V : Type} := ConsistentAt (V := V) .single
abbrev Has {V : Type} := HasAt (V := V) .single
abbrev Accurate {V : Type} := AccurateAt (V := V) .single

theorem Has.close {v t} (h : Frame inv ext (Has inv ext heap) (heap v) t) :
    Has inv ext heap v t := HasAt.close h

end InvarGenT.Runtime
