import InvarGenT.Safety

namespace InvarGenT.Runtime
open Formula
variable {V : Type} {heap : Heap V} {inv : Invariant} {ext : External} {calls : Calls V}

def Store.publish (ρ : Store V) (vs : Locals V) (exports : Exports) : Store V :=
  fun x => match exports.lookup x with
    | some _ => ρ.extend vs x
    | none => ρ x

private theorem lookup_member {x : Name} {s : Scheme} {exports : Exports}
    (found : exports.lookup x = some s) : (x, s) ∈ exports := by
  induction exports with
  | nil => contradiction
  | cons pair rest ih =>
    obtain ⟨y, τ⟩ := pair
    by_cases eq : x = y
    · subst x
      have : τ = s := by simpa using found
      subst τ
      exact .head _
    · apply List.mem_cons_of_mem
      apply ih
      simpa only [List.lookup_cons, show (x == y) = false by simpa using eq] using found

theorem exported_value {v vs p σ x τ} (pub : Publishes p σ x τ)
    (value : ∀ t, σ t → Has inv ext heap v t) (matched : Matches heap p v vs)
    {u} (instanceOf : τ u) : ∃ w, vs.lookup x = some w ∧ Has inv ext heap w u := by
  obtain ⟨t, ht, typed⟩ := pub.2 u instanceOf
  obtain ⟨Δ, bind, aligned⟩ := matched.typed (value t ht)
  have found := typed Δ bind
  rcases aligned.lookup x with ⟨_, no⟩ | ⟨w, s, hv, hs, hw⟩
  · rw [no] at found; contradiction
  · cases Option.some.inj (hs.symm.trans found)
    exact ⟨w, hv, hw⟩

/-- Successful installation of a top-level definition. Primitive values
    come from the external environment. Exports select the visible names. -/
inductive Install (heap : Heap V) (calls : Calls V) (foreign : Name → V) :
    Store V → Item → Store V → Prop where
  | prim {ρ x σ} : Install heap calls foreign ρ (.prim x σ) (ρ.push x (foreign x))
  | define {ρ p σ rhs exports v vs} : Eval heap calls ρ rhs v → Matches heap p v vs →
      Install heap calls foreign ρ (.define p σ rhs exports) (ρ.publish vs exports)
  | recursive {ρ x σ rhs tests v} : Build heap (ρ.push x v) rhs v →
      Install heap calls foreign ρ (.recursive x σ rhs tests) (ρ.push x v)

variable {foreign : Name → V}

def Supplies (inv : Invariant) (ext : External) (heap : Heap V) (foreign : Name → V) :
    Item → Prop
  | .prim x σ => ∀ t, σ t → Has inv ext heap (foreign x) t
  | _ => True

theorem Install.models (accurate : Accurate inv ext heap) (prims : Contract inv ext heap calls)
    {ρ i δ Γ} (step : Install heap calls foreign ρ i δ)
    (supplied : Supplies inv ext heap foreign i) (ok : Item.OK inv Γ i)
    (env : Models (Has inv ext heap) ρ Γ) :
    Models (Has inv ext heap) δ (Item.extend Γ i) := by
  cases step with
  | prim => exact env.push supplied
  | recursive built =>
    cases ok with
    | recursive safe _ typed _ => exact env.push (recursive_allocation env safe built typed)
  | @define p σ rhs exports v vs run matched =>
    cases ok with
    | define _ _ _ typed publishes =>
      intro x u hu
      simp only [Item.extend, Env.publish, Store.publish] at *
      cases eq : exports.lookup x with
      | none =>
        rw [eq] at hu
        exact env x u hu
      | some τ =>
        rw [eq] at hu
        have values := fun t ht => run.preserves accurate prims env (typed t ht)
        obtain ⟨w, hw, good⟩ :=
          exported_value (publishes (x,τ) (lookup_member eq)) values matched (u := u) hu
        simpa only [Store.extend, hw, Option.getD] using good

/-- A focus is a definition being evaluated or a test after installing its
    recursive definition. The prefix can have arbitrary length. -/
inductive Focus (heap : Heap V) (calls : Calls V) (foreign : Name → V) :
    Store V → List Item → Store V → Expr → Prop where
  | definition {ρ p σ e exports rest} :
      Focus heap calls foreign ρ (.define p σ e exports :: rest) ρ e
  | test {ρ x σ rhs tests v e rest} :
      Build heap (ρ.push x v) rhs v → e ∈ tests →
      Focus heap calls foreign ρ (.recursive x σ rhs tests :: rest) (ρ.push x v) e
  | later {ρ δ i rest η e} :
      Install heap calls foreign ρ i δ → Focus heap calls foreign δ rest η e →
      Focus heap calls foreign ρ (i :: rest) η e

theorem Focus.ready (accurate : Accurate inv ext heap) (prims : Contract inv ext heap calls)
    {ρ program δ e Γ} (focus : Focus heap calls foreign ρ program δ e)
    (supplied : ∀ i ∈ program, Supplies inv ext heap foreign i)
    (typed : WellTyped inv Γ program) (env : Models (Has inv ext heap) ρ Γ) :
    Ready inv ext heap δ e := by
  induction focus generalizing Γ with
  | definition =>
    cases typed with
    | cons initial _ =>
      cases initial with
      | define _ sat _ body _ =>
        obtain ⟨_, ht⟩ := sat
        exact ⟨_, _, _, env, body _ ht⟩
  | test built mem =>
    cases typed with
    | cons initial _ =>
      cases initial with
      | recursive safe _ body tests =>
        exact ⟨_, _, _, env.push (recursive_allocation env safe built body), tests _ mem⟩
  | later step _ ih =>
    cases typed with
    | cons initial rest =>
      exact ih (fun i mem => supplied i (.tail _ mem)) rest
        (step.models accurate prims (supplied _ (.head _)) initial env)

/-- Safety corollary for the interpreted checker. This excludes reaching
    reject, failing a numeric assertion and violating a primitive domain.
    It makes no assertion about match exhaustiveness or termination. -/
theorem checked_safety {check : Prop → Formula → Prop} (trust : Reliable check)
    {declared : Ctor → Prop} {facts : Nat → Invariant} {r : Nat}
    (coverage : Covered heap declared) (rounds : Rounds (Rule declared) facts)
    (prims : Contract (facts r) ext heap calls)
    {ρ program δ e η f Γ}
    (supplied : ∀ i ∈ program, Supplies (facts r) ext heap foreign i)
    (env : Models (Has (facts r) ext heap) ρ Γ)
    (ok : Checked check (facts r) Γ program)
    (focus : Focus heap calls foreign ρ program δ e)
    (path : Reaches heap calls δ e η f) :
    ¬ Failure ext (facts r) heap calls η f := by
  have accurate : Accurate (facts r) ext heap := accurate_round coverage rounds r
  have start := focus.ready accurate prims supplied (checked_programs_are_typable trust ok) env
  exact safety accurate prims start path

end InvarGenT.Runtime
