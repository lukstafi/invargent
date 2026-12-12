import InvarGenT.Native.Safety

namespace InvarGenT.Native
open Runtime
variable {V : Type} {heap : Heap V} {calls : Calls V} {s : Config} {foreign : Name → V}
  {inv : Invariant} {ext : External}

inductive Load (s : Config) (heap : Heap V) (calls : Calls V) (foreign : Name → V) :
    Store V → Item → Store V → Prop where
  | prim {ρ x σ} : Load s heap calls foreign ρ (.prim x σ) (ρ.push x (foreign x))
  | define {ρ p σ rhs exports v vs} :
      Run s heap calls ρ rhs v → Matches heap p v vs →
      Load s heap calls foreign ρ (.define p σ rhs exports) (ρ.publish vs exports)
  | recursive {ρ x σ rhs tests v} : Build heap (ρ.push x v) rhs v →
      Load s heap calls foreign ρ (.recursive x σ rhs tests) (ρ.push x v)

private theorem member {x : Name} {σ : Scheme} {xs : Exports}
    (found : xs.lookup x = some σ) : (x, σ) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨y, τ⟩ := a
    by_cases h : x = y
    · subst y
      have : τ = σ := by simpa using found
      exact this ▸ List.mem_cons_self
    · exact .tail _ (ih (by simpa only [List.lookup_cons, show (x == y) = false by simpa using h] using found))

theorem Load.replay {ρ i δ Γ} (accurate : Accurate inv ext (s.view heap))
    (prims : Contract inv ext (s.view heap) calls)
    (step : Load s heap calls foreign ρ i δ)
    (supplied : Supplies inv ext (s.view heap) foreign i) (ok : Item.OK inv Γ (s.item i))
    (env : Models (Has inv ext (s.view heap)) ρ Γ) :
    Install heap calls foreign ρ i δ ∧ Models (Has inv ext (s.view heap)) δ (i.extend Γ) := by
  cases step with
  | prim => exact ⟨.prim,env.push supplied⟩
  | recursive b =>
    cases ok with
    | recursive safe _ typed _ =>
      exact ⟨.recursive b, env.push (recursive_allocation env safe (s.build b) typed)⟩
  | @define p σ rhs exports v vs run matched =>
    cases ok with
    | define _ sat _ typed publishes =>
      obtain ⟨_,ht⟩ := sat
      have all := fun t h => run.preserves accurate prims env (typed t h)
      refine ⟨.define (all _ ht).1.clean matched, ?_⟩
      intro x u hu
      simp only [Item.extend, Env.publish, Store.publish] at *
      cases eq : exports.lookup x with
      | none =>
        rw [eq] at hu
        exact env x u hu
      | some τ =>
        rw [eq] at hu
        obtain ⟨w,hw,good⟩ := exported_value (publishes (x,τ) (member eq))
          (fun t h => (all t h).2) (s.matched matched) (u := u) hu
        simpa only [Store.extend, hw, Option.getD] using good

inductive Start (s : Config) (heap : Heap V) (calls : Calls V) (foreign : Name → V) :
    Store V → List Item → Store V → Expr → Prop where
  | definition {ρ p σ e exports rest} :
      Start s heap calls foreign ρ (.define p σ e exports :: rest) ρ e
  | test {ρ x σ rhs tests v e rest} :
      Build heap (ρ.push x v) rhs v → e ∈ tests →
      Start s heap calls foreign ρ (.recursive x σ rhs tests :: rest) (ρ.push x v) e
  | later {ρ δ i rest η e} :
      Load s heap calls foreign ρ i δ → Start s heap calls foreign δ rest η e →
      Start s heap calls foreign ρ (i :: rest) η e

theorem Start.replay {ρ program δ e Γ} (accurate : Accurate inv ext (s.view heap))
    (prims : Contract inv ext (s.view heap) calls)
    (focus : Start s heap calls foreign ρ program δ e)
    (supplied : ∀ i ∈ program, Supplies inv ext (s.view heap) foreign i)
    (typed : WellTyped inv Γ (program.map s.item))
    (env : Models (Has inv ext (s.view heap)) ρ Γ) :
    Focus heap calls foreign ρ program δ e ∧ Ready inv ext (s.view heap) δ (s.shadow e) := by
  induction focus generalizing Γ with
  | definition =>
    cases typed with
    | cons initial _ =>
      cases initial with
      | define _ sat _ body _ =>
        obtain ⟨_, ht⟩ := sat
        exact ⟨.definition,_,_,_,env,body _ ht⟩
  | test built mem =>
    cases typed with
    | cons initial _ =>
      cases initial with
      | recursive safe _ body tests =>
        exact ⟨.test built mem,_,_,_,env.push (recursive_allocation env safe (s.build built) body),
          tests _ (List.mem_map_of_mem mem)⟩
  | later step _ ih =>
    cases typed with
    | cons initial rest =>
      rw [Config.item_env] at rest
      obtain ⟨installed,newenv⟩ := step.replay accurate prims (supplied _ (.head _)) initial env
      obtain ⟨later,ready⟩ := ih (fun i mem => supplied i (.tail _ mem)) rest newenv
      exact ⟨.later installed later, ready⟩

end InvarGenT.Native

namespace InvarGenT.Native
open Runtime Formula
variable {V : Type} {heap : Heap V} {calls : Calls V} {s : Config} {foreign : Name → V}
  {ext : External}

/-- A single check covers the definitions used to build the environment
    as well as tests and all expressions visited under them. -/
theorem checked_safety {check : Prop → Formula → Prop} (trust : Reliable check)
    {declared : Ctor → Prop} {facts : Nat → Invariant} {r : Nat}
    (coverage : Covered heap declared) (rounds : Rounds (Rule declared) facts)
    (prims : Contract (facts r) ext (s.view heap) calls)
    {ρ program δ e η f Γ}
    (supplied : ∀ i ∈ program, Supplies (facts r) ext (s.view heap) foreign i)
    (env : Models (Has (facts r) ext (s.view heap)) ρ Γ)
    (ok : Checked check (facts r) Γ (program.map s.item))
    (focus : Start s heap calls foreign ρ program δ e)
    (path : Path s heap calls δ e η f) :
    Focus heap calls foreign ρ program δ e ∧ Reaches heap calls δ e η f ∧
      ¬ Bad s ext (facts r) heap calls η f ∧
      (s.static = true → ¬ Overflow s heap calls η f) := by
  have accurate : Accurate (facts r) ext (s.view heap) :=
    accurate_round (s.coverage coverage) rounds r
  obtain ⟨initial,ready⟩ := focus.replay accurate prims supplied
    (checked_programs_are_typable trust ok) env
  exact ⟨initial, safety accurate prims ready path⟩

/-- With no extra checks the conclusion holds up to the first overflow.
    The prefix includes the operands of the comparison or primitive call. -/
theorem exact_prefix {check : Prop → Formula → Prop} (trust : Reliable check)
    {declared : Ctor → Prop} {facts : Nat → Invariant} {r w : Nat}
    (coverage : Covered heap declared) (rounds : Rounds (Rule declared) facts)
    (prims : Contract (facts r) ext heap calls)
    {ρ program δ e η f Γ}
    (supplied : ∀ i ∈ program, Supplies (facts r) ext heap foreign i)
    (env : Models (Has (facts r) ext heap) ρ Γ)
    (ok : Checked check (facts r) Γ program)
    (focus : Start ⟨w,false⟩ heap calls foreign ρ program δ e)
    (path : Path ⟨w,false⟩ heap calls δ e η f) :
    ¬ Bad ⟨w,false⟩ ext (facts r) heap calls η f :=
  (checked_safety (s := ⟨w,false⟩) (ext := ext) (r := r) (Γ := Γ)
    trust coverage rounds (by simpa using prims) (by simpa using supplied)
    (by simpa using env) (by simpa using ok) focus path).2.2.1

end InvarGenT.Native
