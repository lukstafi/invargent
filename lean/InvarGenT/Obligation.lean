import Std

/- Logical core of the checker. Atoms denote propositions in the fixed
   model. Each binder ranges over its own sort or tuple of sorts. A branch
   of a binder is already evaluated at a valuation of the new variables.
   This represents scope without requiring a substitution operation. -/
namespace InvarGenT

inductive Formula where
  | atom (p : Prop)
  | both (f g : Formula)
  | imp (p : Prop) (g : Formula)
  | all {α : Type} (f : α → Formula)
  | ex {α : Type} (f : α → Formula)

namespace Formula

@[simp] def Holds : Formula → Prop
  | atom p => p
  | both f g => f.Holds ∧ g.Holds
  | imp p g => p → g.Holds
  | all f => ∀ x, (f x).Holds
  | ex f => ∃ x, (f x).Holds

/-- A family of obligations, indexed by the universal variables in scope.
    An existential goal is sent whole, including conjunctions in its body. -/
def split (check : Prop → Formula → Prop) (ctx : Prop) : Formula → Prop
  | both f g => split check ctx f ∧ split check ctx g
  | all f => ∀ x, split check ctx (f x)
  | imp p g => split check (ctx ∧ p) g
  | atom p => check ctx (atom p)
  | ex f => check ctx (ex f)

def Valid (ctx : Prop) (goal : Formula) := ctx → goal.Holds

theorem split_iff (ctx : Prop) (g : Formula) :
    split Valid ctx g ↔ Valid ctx g := by
  induction g generalizing ctx with
  | both f g ih jh => simp only [split, ih, jh, Valid, Holds, forall_and]
  | imp p f ih => simp only [split, ih, Valid, Holds, and_imp]
  | all f ih =>
    simp only [split, ih, Valid, Holds]
    exact ⟨fun h c x => h x c, fun h x c => h c x⟩
  | atom | ex => rfl

variable {check : Prop → Formula → Prop}

/-- The only solver hypothesis. Unknown and timeout need no interpretation. -/
def Reliable (check : Prop → Formula → Prop) :=
  ∀ p f, check p f → ¬ (p ∧ ¬ f.Holds)

theorem sound (trust : Reliable check) {ctx : Prop} {g : Formula}
    (ok : split check ctx g) : Valid ctx g := by
  apply (split_iff ctx g).mp
  induction g generalizing ctx with
  | both f g ih jh => exact ⟨ih ok.1, jh ok.2⟩
  | imp p f ih => exact ih ok
  | all f ih => exact fun x => ih x (ok x)
  | atom | ex =>
    intro c
    exact Classical.byContradiction fun hn => trust _ _ ok ⟨c, hn⟩

/-- Certificate of preprocessing, read from source goal to solver goal.
    In witness and onePoint the term t is chosen outside the inner binder.
    The generalization to a defining predicate needs proof of existence. -/
inductive Prepare : Formula → Formula → Prop
  | refl (g) : Prepare g g
  | trans {f g h} : Prepare f g → Prepare g h → Prepare f h
  | both {a b c d} : Prepare a c → Prepare b d → Prepare (.both a b) (.both c d)
  | under {p f g} : (p → Prepare f g) → Prepare (.imp p f) (.imp p g)
  | all {α : Type} {f g : α → Formula} :
      (∀ x, Prepare (f x) (g x)) → Prepare (.all f) (.all g)
  | ex {α : Type} {f g : α → Formula} :
      (∀ x, Prepare (f x) (g x)) → Prepare (.ex f) (.ex g)
  | onePoint {α : Type} (t : α) (f : α → Formula) :
      Prepare (.ex fun x => .both (.atom (x = t)) (f x)) (f t)
  | witness {α : Type} (d : α → Prop) (total : ∃ x, d x) (f : α → Formula) :
      Prepare (.ex f) (.all fun x => .imp (d x) (f x))
  | decompose {α β : Type} (c : α → β) (inj : ∀ {x y}, c x = c y → x = y) (x y : α) :
      Prepare (.atom (c x = c y)) (.atom (x = y))

theorem Prepare.reflect {f g : Formula} (p : Prepare f g) : g.Holds → f.Holds := by
  induction p with
  | refl => exact id
  | trans _ _ left right => exact fun h => left (right h)
  | both _ _ left right => exact fun h => ⟨left h.1, right h.2⟩
  | under _ ih => exact fun h hp => ih hp (h hp)
  | all _ ih => exact fun h x => ih x (h x)
  | ex _ ih =>
    rintro ⟨x, hx⟩
    exact ⟨x, ih x hx⟩
  | onePoint t => exact fun h => ⟨t, rfl, h⟩
  | witness _ total =>
    obtain ⟨x, hx⟩ := total
    exact fun h => ⟨x, h x hx⟩
  | decompose c => exact fun h => congrArg c h

theorem onePoint_iff {α : Type} (t : α) (f : α → Formula) :
    (ex fun x => both (atom (x = t)) (f x)).Holds ↔ (f t).Holds := by simp

theorem decompose_iff {α β : Type} (c : α → β) (inj : ∀ {x y}, c x = c y → x = y) (x y : α) :
    (atom (c x = c y)).Holds ↔ (atom (x = y)).Holds := ⟨fun h => inj h, congrArg c⟩

def Accepted (check : Prop → Formula → Prop) (f : Formula) : Prop :=
  ∃ g, Prepare f g ∧ split check True g

theorem accepted_holds (trust : Reliable check) {f : Formula}
    (ok : Accepted check f) : f.Holds := by
  obtain ⟨g, prep, pass⟩ := ok
  exact prep.reflect (sound trust pass trivial)

section Controls

-- Splitting a conjunction below ∃ could let each conjunct choose a different x.
example : (ex fun x : Bool => atom (x = true)).Holds ∧
    (ex fun x : Bool => atom (x = false)).Holds ∧
    ¬ (ex fun x : Bool => both (atom (x = true)) (atom (x = false))).Holds := by simp

-- A call's witness has to be fixed before opening its result.
example : (all fun y : Bool => ex fun x => atom (x = y)).Holds ∧
    ¬ (ex fun x : Bool => all fun y => atom (x = y)).Holds := by simp

-- Totality rules out a vacuous witness definition.
example : (all fun x : Int => imp (x = x+1) (atom False)).Holds ∧
    ¬ (ex fun _ : Int => atom False).Holds := by simp; intro x; omega

end Controls
end Formula
end InvarGenT
