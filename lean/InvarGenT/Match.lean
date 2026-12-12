import InvarGenT.Heap

namespace InvarGenT.Runtime
open Formula
variable {V : Type} {heap : Heap V} {mode : Mode} {inv : Invariant} {ext : External}

abbrev Locals (V : Type) := List (Name × V)

def Store.extend (ρ : Store V) (vs : Locals V) : Store V :=
  fun x => (vs.lookup x).getD (ρ x)

/-- Keep the order of the bindings. Even when a name is shadowed the
    invariant must hold for every entry that the checker inspected. -/
inductive Aligned (R : Relation V) : Locals V → Bindings → Prop where
  | nil : Aligned R [] []
  | cons {x v t vs Δ} : R v t → Aligned R vs Δ → Aligned R ((x,v)::vs) ((x,t)::Δ)

namespace Aligned
variable {R : Relation V}

theorem append {vs Δ ws Θ} (hl : Aligned R vs Δ) (hr : Aligned R ws Θ) :
    Aligned R (vs ++ ws) (Δ ++ Θ) := by
  induction hl with
  | nil => exact hr
  | cons h _ ih => exact .cons h ih

theorem fields {n : Nat} {vs : Fin n → Locals V} {Δ : Fin n → Bindings}
    (h : ∀ i, Aligned R (vs i) (Δ i)) :
    Aligned R (List.ofFn vs).flatten (gather Δ) := by
  induction n with
  | zero => simp [gather]; exact .nil
  | succ n ih =>
    simp only [gather, List.ofFn_succ, List.flatten_cons]
    exact (h 0).append (ih (vs := fun i => vs i.succ) (Δ := fun i => Δ i.succ)
      (fun i => h i.succ))

theorem all {vs Δ} (ok : Aligned R vs Δ) :
    ∀ entry ∈ Δ, ∃ v, R v entry.2 := by
  induction ok with
  | nil => simp
  | cons h _ ih =>
    intro entry mem
    rcases List.mem_cons.mp mem with eq | tail
    · subst entry; exact ⟨_, h⟩
    · exact ih _ tail

theorem lookup {vs Δ} (ok : Aligned R vs Δ) (x : Name) :
    (vs.lookup x = none ∧ Δ.lookup x = none) ∨
    ∃ v t, vs.lookup x = some v ∧ Δ.lookup x = some t ∧ R v t := by
  induction ok with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | @cons y v t _ _ h _ ih =>
    by_cases eq : x = y
    · subst x
      exact Or.inr ⟨v,t,by simp,by simp,h⟩
    · simpa only [List.lookup, show (x == y) = false by simpa using eq] using ih

theorem models {ρ Γ vs Δ} (ok : Aligned R vs Δ) (env : Models R ρ Γ) :
    Models R (ρ.extend vs) (Γ.extend Δ) := by
  intro x t ht
  rcases ok.lookup x with ⟨u,w⟩ | ⟨v,s,u,w,h⟩
  · simp only [Env.extend, Store.extend, u, w, Option.getD] at *
    exact env x t ht
  · simp only [Env.extend, Store.extend, u, w, Option.getD] at *
    exact ht.symm ▸ h

end Aligned

/-- Operational matching inspects constructor identities and fields.
    It has no access to indices, guards or typing evidence. -/
inductive Matches (heap : Heap V) : Pat → V → Locals V → Prop where
  | wild (v) : Matches heap .wild v []
  | bind (x v) : Matches heap (.bind x) v [(x,v)]
  | both {p q v vs ws} :
      Matches heap p v vs → Matches heap q v ws → Matches heap (.both p q) v (vs ++ ws)
  | block {k : Ctor} {args : Fin k.arity → Pat} {v} {fields : Fin k.arity → V}
      {vs : Fin k.arity → Locals V} :
      heap v = .block k fields → (∀ i, Matches heap (args i) (fields i) (vs i)) →
      Matches heap (.ctor k args) v (List.ofFn vs).flatten

/-- Inversion needs no downward fit premise. This also covers a negative
    arm whose very pattern type is inconsistent with the scrutinee. -/
theorem Matches.typed {p v vs t} (matched : Matches heap p v vs)
    (value : HasAt mode inv ext heap v t) :
    ∃ Δ, p.Binds t Δ ∧ Aligned (HasAt mode inv ext heap) vs Δ := by
  induction matched generalizing t with
  | wild => exact ⟨_, .wild _, .nil⟩
  | bind => exact ⟨_, .bind _ _, .cons value .nil⟩
  | both _ _ left right =>
    obtain ⟨_, l, hl⟩ := left value
    obtain ⟨_, r, hr⟩ := right value
    exact ⟨_, .both l r, hl.append hr⟩
  | block eq _ ih =>
    have frame := value.observe
    rw [eq] at frame
    cases frame with
    | block a b guard fields =>
      have children := fun i => ih i (fields i)
      let Δ := fun i => (children i).choose
      exact ⟨_, .ctor a b Δ guard (fun i => (children i).choose_spec.1),
        Aligned.fields (fun i => (children i).choose_spec.2)⟩

theorem Clause.enter {p v vs t u c recv Γ m} {l r : Fin m → Expr} {e}
    (arm : Branch inv mode recv c Γ p l r e t u)
    (accurate : AccurateAt mode inv ext heap)
    (matched : Matches heap p v vs) (value : HasAt mode inv ext heap v t) :
    ∃ Δ, Aligned (HasAt mode inv ext heap) vs Δ ∧ GuardChecks inv mode c (Γ.extend Δ) l r e u := by
  cases arm with
  | arm _ go =>
    obtain ⟨Δ, bind, aligned⟩ := matched.typed value
    refine ⟨Δ, aligned, go Δ bind fun _ => ⟨accurate _ _ value, ?_⟩⟩
    intro entry mem
    obtain ⟨w, hw⟩ := aligned.all entry mem
    exact accurate w _ hw

/-- An address may have many types, but the integer stored there
    determines its index. -/
theorem Aligned.same_numeric {vs : Locals V} {Δ Θ : Bindings}
    (a : Aligned (HasAt mode inv ext heap) vs Δ) (b : Aligned (HasAt mode inv ext heap) vs Θ)
    (l : Numeric Δ) (r : Numeric Θ) : Δ = Θ := by
  induction a generalizing Θ with
  | nil => cases b; rfl
  | @cons x v t vs Δ here _ ih =>
    cases b with
    | @cons _ _ u _ Θ there rest =>
      obtain ⟨i,ti⟩ := l _ (.head _)
      obtain ⟨j,uj⟩ := r _ (.head _)
      change t = .int i at ti
      change u = .int j at uj
      subst t u
      have eq := Node.integer.inj (there.integer.symm.trans here.integer)
      rw [eq,ih rest (fun e h => l e (.tail _ h)) (fun e h => r e (.tail _ h))]

theorem Matches.common {p v vs} {I : Type} (first : I) {types : I → Ty}
    (matched : Matches heap p v vs)
    (values : ∀ i, HasAt mode inv ext heap v (types i))
    (numeric : ∀ i Δ, p.Binds (types i) Δ → Numeric Δ) :
    ∃ Δ, (∀ i, p.Binds (types i) Δ) ∧ Aligned (HasAt mode inv ext heap) vs Δ := by
  obtain ⟨Δ,bind,aligned⟩ := matched.typed (values first)
  refine ⟨Δ,?_,aligned⟩
  intro i
  obtain ⟨Θ,other,also⟩ := matched.typed (values i)
  rwa [aligned.same_numeric also (numeric _ _ bind) (numeric _ _ other)]

end InvarGenT.Runtime
