import InvarGenT.Invariants.Syntax

/- Names are lexical. Inside a definition a generalized name shadows a
   witness with the same spelling. The continuation still sees the original
   witness. This is the effect of using fresh checker names for binders. -/
namespace InvarGenT.Invariants

structure Scope where
  universal : List Var
  witnesses : List Var

namespace Scope

def empty : Scope := ⟨[], []⟩

/-- Free names outside the enclosing environment. Include the guard
    when discovering new witnesses, as in Terms.letrec_scope. -/
def fresh (C : Scope) (s : Spec) : List Var :=
  s.names.filter fun x => decide (x ∉ s.params ∧ x ∉ C.universal ∧ x ∉ C.witnesses)

/-- Scope in the continuation. -/
def resume (C : Scope) (s : Spec) : Scope :=
  ⟨C.universal, C.fresh s ++ C.witnesses⟩

/-- Scope on the right-hand side. -/
def inside (C : Scope) (s : Spec) : Scope :=
  ⟨s.params ++ C.universal, (C.resume s).witnesses.filter (fun x => decide (x ∉ s.params))⟩

def bind (C : Scope) (s : Spec) (ρ w : Val) := replace ρ (C.fresh s) w

def enter (C : Scope) (s : Spec) (ρ w u : Val) :=
  replace (C.bind s ρ w) s.params u

@[simp] theorem new_name (C : Scope) (s : Spec) (x : Var) :
    x ∈ C.fresh s ↔ x ∈ s.names ∧ x ∉ s.params ∧ x ∉ C.universal ∧ x ∉ C.witnesses := by
  simp [fresh]

@[simp] theorem in_definition (C : Scope) (s : Spec) (x : Var) :
    x ∈ (C.inside s).witnesses ↔
      (x ∈ C.fresh s ∨ x ∈ C.witnesses) ∧ x ∉ s.params := by
  simp only [inside, resume, List.mem_filter, List.mem_append, decide_eq_true_eq]

/-- Every reference has a binder in the body. -/
theorem closed (C : Scope) (s : Spec) {x : Var} (hx : x ∈ s.names) :
    x ∈ (C.inside s).universal ∨ x ∈ (C.inside s).witnesses := by
  by_cases own : x ∈ s.params
  · exact .inl (List.mem_append_left _ own)
  by_cases old : x ∈ C.universal
  · exact .inl (List.mem_append_right _ old)
  right
  refine (in_definition ..).mpr ⟨?_, own⟩
  by_cases w : x ∈ C.witnesses
  · exact .inr w
  · exact .inl ((new_name ..).mpr ⟨hx, own, old, w⟩)

def Separated (C : Scope) := ∀ x ∈ C.universal, x ∉ C.witnesses

theorem empty_separated : empty.Separated := by simp [Separated, empty]

theorem Separated.resume {C : Scope} (ok : C.Separated) (s : Spec) :
    (C.resume s).Separated := by
  intro x universal witness
  rcases List.mem_append.mp witness with new | old
  · exact ((new_name ..).mp new).2.2.1 universal
  · exact ok x universal old

theorem Separated.inside {C : Scope} (ok : C.Separated) (s : Spec) :
    (C.inside s).Separated := by
  intro x universal witness
  obtain ⟨mem, free⟩ := (in_definition ..).mp witness
  exact ok.resume s x ((List.mem_append.mp universal).resolve_left free)
    (List.mem_append.mpr mem)

/-- Two valuations differ only in solver-chosen witnesses. -/
def Varies (C : Scope) (ρ τ : Val) : Prop := ∀ x, x ∉ C.witnesses → ρ x = τ x

variable {C : Scope} {s : Spec} {ρ τ : Val}

theorem Varies.refl (C : Scope) (ρ : Val) : C.Varies ρ ρ := fun _ _ => rfl

theorem Varies.resume (h : C.Varies ρ τ) (s : Spec) (w z : Val) :
    (C.resume s).Varies (C.bind s ρ w) (C.bind s τ z) := by
  intro x absent
  have fresh : x ∉ C.fresh s := fun hx => absent (List.mem_append_left _ hx)
  have old : x ∉ C.witnesses := fun hx => absent (List.mem_append_right _ hx)
  simp only [bind, replace, if_neg fresh, h x old]

theorem Varies.inside (h : C.Varies ρ τ) (s : Spec) (w z u : Val) :
    (C.inside s).Varies (C.enter s ρ w u) (C.enter s τ z u) := by
  intro x absent
  by_cases own : x ∈ s.params
  · simp only [enter, replace, if_pos own]
  have old : x ∉ (C.resume s).witnesses := by
    intro mem
    exact absent (List.mem_filter.mpr ⟨mem, decide_eq_true own⟩)
  simp only [enter, replace, if_neg own, h.resume s w z x old]

def clear (C : Scope) (xs : List Var) : Bool :=
  xs.all (fun x => decide (x ∉ C.witnesses))

theorem clear_iff (C : Scope) (xs : List Var) :
    C.clear xs = true ↔ ∀ x ∈ xs, x ∉ C.witnesses := by simp [clear]

theorem Varies.agree (h : C.Varies ρ τ) {xs : List Var} (ok : C.clear xs = true) :
    Agree ρ τ xs := fun x hx => h x ((clear_iff ..).mp ok x hx)

/-- The checker's test on the renamed definition type. -/
def allow (C : Scope) (s : Spec) : Bool := (C.inside s).clear s.type.fv

/-- A stronger option also makes the scheme guard independent of witnesses. -/
def guardAware (C : Scope) (s : Spec) : Bool := (C.inside s).clear s.names

theorem guardAware_allow (ok : C.guardAware s = true) : C.allow s = true :=
  (clear_iff ..).mpr fun x hx => (clear_iff ..).mp ok x (List.mem_append_left _ hx)

/-- An enabled definition mentions only generalized names and enclosing
    universal names. The converse holds in any well-scoped environment. -/
theorem allow_iff (C : Scope) (s : Spec)
    (disjoint : C.Separated) :
    C.allow s = true ↔ ∀ x ∈ s.type.fv, x ∈ s.params ∨ x ∈ C.universal := by
  rw [allow, clear_iff]
  constructor
  · intro ok x hx
    have known := (C.closed s (List.mem_append_left _ hx)).resolve_right (ok x hx)
    exact List.mem_append.mp known
  · intro all x hx mem
    obtain ⟨old, free⟩ := (in_definition ..).mp mem
    have inherited := (all x hx).resolve_left free
    rcases old with added | witness
    · exact ((new_name ..).mp added).2.2.1 inherited
    · exact disjoint x inherited witness

theorem stable_type (ok : C.allow s = true) (h : C.Varies ρ τ) (w z u : Val) :
    s.type.eval (C.enter s ρ w u) = s.type.eval (C.enter s τ z u) :=
  s.type.stable ((h.inside s w z u).agree ok)

theorem stable_guard (ok : C.guardAware s = true) (h : C.Varies ρ τ) (w z u : Val) :
    s.admits (C.enter s ρ w u) ↔ s.admits (C.enter s τ z u) :=
  s.stable ((h.inside s w z u).agree ok)

theorem stable_instances (ok : C.guardAware s = true) (h : C.Varies ρ τ) (w z : Val) :
    s.instances (C.bind s ρ w) = s.instances (C.bind s τ z) := by
  funext t
  apply propext
  change (∃ u, s.admits (C.enter s ρ w u) ∧ t = s.type.eval (C.enter s ρ w u)) ↔
    ∃ u, s.admits (C.enter s τ z u) ∧ t = s.type.eval (C.enter s τ z u)
  simp only [stable_type (guardAware_allow ok) h w z, stable_guard ok h w z]

end Scope
end InvarGenT.Invariants
