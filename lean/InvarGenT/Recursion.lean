import InvarGenT.Match

namespace InvarGenT.Runtime

variable {V : Type} {heap : Heap V} {mode : Mode} {inv : Invariant} {ext : External}

/-- A recursive allocation describes graph edges, without evaluating any
    field by calling a function or forcing a back edge. The outer variable
    case allows aliases. A direct alias to self fails the value check. -/
inductive Build (heap : Heap V) (ρ : Store V) : Expr → V → Prop where
  | var (x) : Build heap ρ (.var x) (ρ x)
  | lit {n v} : heap v = .integer n → Build heap ρ (.lit n) v
  | block {v} {k : Ctor} {es : Fin k.arity → Expr} {ws : Fin k.arity → V} :
      heap v = .block k ws → (∀ i, Build heap ρ (es i) (ws i)) → Build heap ρ (.ctor k es) v
  | closure {v n} {p : Fin n → Pat} {m : Fin n → Nat}
      {l r : (i : Fin n) → Fin (m i) → Expr} {e : Fin n → Expr} :
      heap v = .closure ρ (.abs p m l r e) → Build heap ρ (.abs p m l r e) v

/-- The candidate contains all the new objects at every type supplied
    by a derivation of their allocating expression in the recursive scope. -/
def CandidateAt (mode : Mode) (inv : Invariant) (ext : External) (heap : Heap V)
    (ρ : Store V) (Γ : Env) (v : V) (t : Ty) :=
  HasAt mode inv ext heap v t ∨ ∃ e c, Build heap ρ e v ∧ Judgment inv mode c Γ e t

private theorem build_frame {ρ : Store V} {Γ : Env} {x : Name} {σ : Scheme} {v : V}
    (env : Models (HasAt mode inv ext heap) ρ Γ)
    (self : ∀ u, σ u → CandidateAt mode inv ext heap (ρ.push x v) (Γ.push x σ) v u)
    {w e t c} (built : Build heap (ρ.push x v) e w)
    (typed : Judgment inv mode c (Γ.push x σ) e t) (other : e ≠ .var x) :
    FrameAt mode inv ext (CandidateAt mode inv ext heap (ρ.push x v) (Γ.push x σ)) (heap w) t := by
  cases built with
  | var y =>
    have ne : y ≠ x := by intro eq; apply other; rw [eq]
    cases typed with
    | var inst =>
      simp only [Store.push, Env.push, if_neg ne] at *
      exact (env y t inst).observe.mono fun _ _ h => .inl h
  | lit eq =>
    cases typed
    rw [eq]
    exact .integer _
  | block eq children =>
    cases typed with
    | ctor a b guard fields =>
      rw [eq]
      exact .block a b guard fun i => .inr ⟨_, _, children i, fields i⟩
  | closure eq =>
    cases typed with
    | abs arms =>
      rw [eq]
      have lifted : Models (CandidateAt mode inv ext heap (ρ.push x v) (Γ.push x σ)) ρ Γ :=
        fun y u h => .inl (env y u h)
      exact .closure (lifted.push self) (.abs arms)

/-- Polymorphic recursion on a graph. The proof constructs a consistent
    relation simultaneously for every instance of the recursive scheme. -/
theorem recursive_allocation {ρ : Store V} {Γ : Env} {x : Name} {σ : Scheme} {v e}
    (env : Models (HasAt mode inv ext heap) ρ Γ) (safe : Expr.RecValue (some x) e)
    (built : Build heap (ρ.push x v) e v)
    (typed : ∀ t, σ t → Judgment inv mode true (Γ.push x σ) e t) :
    ∀ t, σ t → HasAt mode inv ext heap v t := by
  let R := CandidateAt mode inv ext heap (ρ.push x v) (Γ.push x σ)
  have self : ∀ t, σ t → R v t := fun t h => .inr ⟨e, true, built, typed t h⟩
  have guarded : e ≠ .var x := by
    intro eq
    subst e
    exact safe rfl
  have consistent : ConsistentAt mode inv ext heap R := by
    rintro w t (old | ⟨a, c, alloc, deriv⟩)
    · exact old.observe.mono fun _ _ h => .inl h
    by_cases eq : a = .var x
    · subst a
      cases alloc
      cases deriv with
      | var inst =>
        simp only [Store.push, Env.push, if_true] at *
        exact build_frame env self built (typed t inst) guarded
    · exact build_frame env self alloc deriv eq
  exact fun t h => ⟨R, consistent, self t h⟩


end InvarGenT.Runtime

namespace InvarGenT.Runtime.Spiral

def tower (n : Int) : Ty := .data 2 [] [n]

def step : Ctor where
  arity := 1
  Public := Int
  Hidden := Unit
  result := tower
  datatype n := ⟨2, [], [n], rfl⟩
  guard _ _ := True
  field n _ _ := tower (n-1)

def scheme : Scheme := fun t => ∃ n, t = tower n
def rhs := Expr.ctor step (fun _ => .var 0)
def heap : Heap Unit := fun _ => .block step (fun _ => ())
def store : Store Unit := fun _ => ()
def empty : Env := fun _ _ => False
def noExt : External := fun _ _ _ => False

theorem built : Build heap (store.push 0 ()) rhs () :=
  .block (ws := fun _ => ()) rfl (fun _ => .var 0)

theorem instances (inv : Invariant) (t : Ty) (inst : scheme t) :
    Typed inv true (empty.push 0 scheme) rhs t := by
  obtain ⟨n, rfl⟩ := inst
  exact .ctor (k := step) n () trivial (fun _ => .var ⟨n-1, rfl⟩)

theorem all_indices (inv : Invariant) (n : Int) :
    Has inv noExt heap () (tower n) :=
  recursive_allocation (Γ := empty) (σ := scheme) (x := 0) (e := rhs) (ρ := store) (fun _ _ h => h.elim)
    (fun _ => trivial) built (instances inv) _ ⟨n, rfl⟩

theorem negative_index {declared : Ctor → Prop} {facts : Nat → Invariant}
    (known : declared step) (rounds : Rounds (Rule declared) facts) (r : Nat) :
    facts r (tower (-1)) := by
  have coverage : Covered heap declared := by
    intro v k fields eq
    cases eq
    exact known
  exact accurate_round coverage rounds r _ _ (all_indices _ _)

end InvarGenT.Runtime.Spiral
