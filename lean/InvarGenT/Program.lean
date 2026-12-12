import InvarGenT.Generation

namespace InvarGenT
open Formula

/-- Strengthening the premises on actual arguments preserves a derivation.
    This lets definitions checked on the first attempt coexist with those
    that needed a retry. -/
theorem Judgment.map (target : Mode → Mode) (keep : target .shared = .shared)
    {weak strong : Invariant} (entails : ∀ t, strong t → weak t)
    {mode c Γ e t} (h : Judgment weak mode c Γ e t) :
    Judgment strong (target mode) c Γ e t := by
  induction h using Judgment.rec
    (motive_2 := fun m a b Γ p _ l r e s t _ => Branch strong (target m) a b Γ p l r e s t)
    (motive_3 := fun m c Γ _ l r e t _ => GuardChecks strong (target m) c Γ l r e t) with
  | var h => exact .var h
  | lit n => exact .lit n
  | add _ _ i j => exact .add i j
  | scale k _ i => exact .scale k i
  | ctor a b guard _ ih => exact .ctor a b guard ih
  | app _ _ i j => exact .app i j
  | abs _ ih => exact .abs ih
  | assertLe _ _ le _ i j k => exact .assertLe i j le k
  | assertEq _ _ _ i j k => exact .assertEq i j k
  | letIn _ _ i j => exact .letIn i j
  | shared first types _ fit numeric _ ih jh =>
    rw [keep] at ih jh ⊢
    exact .shared first types ih fit numeric jh
  | letRec safe _ sat _ i j => exact .letRec safe i sat j
  | arm fit _ ih =>
    refine .arm fit fun Δ binds facts => ih Δ binds ?_
    intro yes
    exact ⟨entails _ (facts yes).1, fun x hx => entails _ ((facts yes).2 x hx)⟩
  | guards a b _ _ _ i j k => exact .guards a b i j k

theorem Typed.strengthen {weak strong : Invariant} (entails : ∀ t, strong t → weak t)
    {c Γ e t} (h : Typed weak c Γ e t) : Typed strong c Γ e t :=
  Judgment.map id rfl entails h

theorem Typed.shared {inv : Invariant} {c Γ e t} (h : Typed inv c Γ e t) :
    Judgment inv .shared c Γ e t :=
  Judgment.map (fun _ => .shared) rfl (fun _ h => h) h

end InvarGenT

namespace InvarGenT
open Formula

abbrev Exports := List (Name × Scheme)

def Env.publish (Γ : Env) (exports : Exports) : Env :=
  fun x => (exports.lookup x).getD (Γ x)

/-- A closed type with no generalized variables has at most one ground
    instance. This is the extensional value restriction used below. -/
def Monomorphic (σ : Scheme) := ∀ a b, σ a → σ b → a = b

def Generalizable (e : Expr) (σ : Scheme) (exports : Exports) :=
  e.Value ∨ (Monomorphic σ ∧ ∀ x ∈ exports, Monomorphic x.2)

/-- A published instance selects the definition instance first. Every
    hidden choice of a matching constructor must give that published type. -/
def Publishes (p : Pat) (σ : Scheme) (x : Name) (τ : Scheme) :=
  p.names x ∧ ∀ u, τ u → ∃ t, σ t ∧ ∀ Δ, p.Binds t Δ → Δ.lookup x = some u

def publicationGoal (p : Pat) (σ : Scheme) (x : Name) (τ : Scheme) : Formula :=
  .both (.atom (p.names x))
    (.all fun u => .imp (τ u) (.ex fun t => .both (.atom (σ t))
      (.all fun Δ => .imp (p.up t Δ) (.atom (Δ.lookup x = some u)))))

@[simp] theorem publication_iff (p : Pat) (σ : Scheme) (x : Name) (τ : Scheme) :
    (publicationGoal p σ x τ).Holds ↔ Publishes p σ x τ := by
  simp [publicationGoal, Publishes]

/-- The datatype signature is fixed for the program. A primitive extends
    the environment with an assumed contract. -/
inductive Item where
  | prim (x : Name) (σ : Scheme)
  | define (p : Pat) (σ : Scheme) (rhs : Expr) (exports : Exports)
  | recursive (x : Name) (σ : Scheme) (rhs : Expr) (tests : List Expr)

namespace Item

def extend (Γ : Env) : Item → Env
  | .prim x σ | .recursive x σ _ _ => Γ.push x σ
  | .define _ _ _ exports => Γ.publish exports

inductive OK (inv : Invariant) (Γ : Env) : Item → Prop where
  | prim (x σ) : OK inv Γ (.prim x σ)
  | define {p : Pat} {σ : Scheme} {rhs exports} :
      Generalizable rhs σ exports → (∃ t, σ t) →
      (∀ t, σ t → p.Fits t) → (∀ t, σ t → Typed inv true Γ rhs t) →
      (∀ entry ∈ exports, Publishes p σ entry.1 entry.2) →
      OK inv Γ (.define p σ rhs exports)
  | recursive {x} {σ : Scheme} {rhs : Expr} {tests : List Expr} :
      rhs.RecValue (some x) → (∃ t, σ t) →
      (∀ t, σ t → Typed inv true (Γ.push x σ) rhs t) →
      (∀ e ∈ tests, Typed inv false (Γ.push x σ) e .bool) →
      OK inv Γ (.recursive x σ rhs tests)

def goal (inv : Invariant) (Γ : Env) : Item → Formula
  | .prim .. => .atom True
  | .define p σ rhs exports =>
    .both (.atom (Generalizable rhs σ exports))
      (.both (.all fun t => .imp (σ t) (.both (p.down t) (gen inv true Γ rhs t)))
        (.both (.ex fun t => .atom (σ t))
          (conjoin (fun entry => publicationGoal p σ entry.1 entry.2) exports)))
  | .recursive x σ rhs tests =>
    let Δ := Γ.push x σ
    .both (.atom (rhs.RecValue (some x)))
      (.both (.all fun t => .imp (σ t) (gen inv true Δ rhs t))
        (.both (.ex fun t => .atom (σ t))
          (conjoin (fun e => gen inv false Δ e .bool) tests)))

theorem goal_iff (inv : Invariant) (Γ : Env) (item : Item) :
    (goal inv Γ item).Holds ↔ OK inv Γ item := by
  cases item with
  | prim => exact ⟨fun _ => .prim _ _, fun _ => trivial⟩
  | define p σ rhs exports =>
    simp only [goal, Holds, Pat.down_iff, gen_iff, holds_conjoin, publication_iff]
    constructor
    · rintro ⟨safe, h, sat, pub⟩
      exact .define safe sat (fun t ht => (h t ht).1) (fun t ht => (h t ht).2) pub
    · intro h
      cases h with
      | define safe sat fit body pub =>
        exact ⟨safe, fun t ht => ⟨fit t ht, body t ht⟩, sat, pub⟩
  | recursive x σ rhs tests =>
    simp only [goal, Holds, gen_iff, holds_conjoin]
    constructor
    · rintro ⟨safe, body, sat, test⟩
      exact .recursive safe sat body test
    · intro h
      cases h with
      | recursive safe sat body test => exact ⟨safe, body, sat, test⟩

theorem OK.strengthen {weak strong : Invariant} (entails : ∀ t, strong t → weak t)
    {Γ i} (ok : OK weak Γ i) : OK strong Γ i := by
  cases ok with
  | prim => exact .prim _ _
  | define safe sat fit body pub =>
    exact .define safe sat fit (fun t h => (body t h).strengthen entails) pub
  | recursive safe sat body test =>
    exact .recursive safe sat (fun t h => (body t h).strengthen entails)
      (fun e h => (test e h).strengthen entails)

end Item

inductive WellTyped (inv : Invariant) : Env → List Item → Prop where
  | nil (Γ) : WellTyped inv Γ []
  | cons {Γ i rest} : Item.OK inv Γ i → WellTyped inv (Item.extend Γ i) rest →
      WellTyped inv Γ (i :: rest)

/-- An accepting trace records which attempt succeeded for each item.
    Each retry has to justify the entire item again. -/
def Checked (check : Prop → Formula → Prop) (inv : Invariant) (Γ : Env) :
    List Item → Prop
  | [] => True
  | i :: rest =>
    (Accepted check (Item.goal (fun _ => True) Γ i) ∨ Accepted check (Item.goal inv Γ i)) ∧
    Checked check inv (Item.extend Γ i) rest

/-- ICFP thm:checked in the interpreted core. The conclusion is a
    derivation in the system extended by inv. The semantic justification
    for adding inv is a separate theorem about values. -/
theorem checked_programs_are_typable {check : Prop → Formula → Prop}
    (trust : Reliable check) {inv : Invariant} {Γ : Env} {program : List Item}
    (ok : Checked check inv Γ program) : WellTyped inv Γ program := by
  induction program generalizing Γ with
  | nil => exact .nil _
  | cons item rest ih =>
    obtain ⟨first | retry, tail⟩ := ok
    · have typed := (Item.goal_iff ..).mp (accepted_holds trust first)
      exact .cons (typed.strengthen (fun _ _ => trivial)) (ih tail)
    · exact .cons ((Item.goal_iff ..).mp (accepted_holds trust retry)) (ih tail)

end InvarGenT

namespace InvarGenT
open Formula

theorem valid_reliable : Reliable Valid :=
  fun _ _ h ⟨p, no⟩ => no (h p)

theorem ideal_iff (g : Formula) : Accepted Valid g ↔ g.Holds := by
  exact ⟨accepted_holds valid_reliable, fun h =>
    ⟨g, .refl _, (split_iff True g).mpr (fun _ => h)⟩⟩

/-- The identity binding needs no separate obligation when the published
    scheme is the original one. More generally, publication is subsumption. -/
theorem variable_publication (x : Name) (σ τ : Scheme) :
    Publishes (.bind x) σ x τ ↔ ∀ u, τ u → σ u := by
  unfold Publishes
  constructor
  · intro h u hu
    obtain ⟨t, ht, publish⟩ := h.2 u hu
    have eq : t = u := by simpa using publish _ (.bind x t)
    exact eq ▸ ht
  · intro sub
    refine ⟨rfl, fun u hu => ⟨u, sub u hu, ?_⟩⟩
    intro Δ bind
    cases bind
    simp

end InvarGenT
