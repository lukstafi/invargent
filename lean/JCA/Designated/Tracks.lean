import JCA.Designated.Colours

namespace JCA.Designated.Tracks

variable {S B : Type} {rank : S → Nat}

/-- A rule label records the two ground sides. Only a fixed finite
    set of labels is used when the ground rules and tests are fixed. -/
inductive Stamp (rank : S → Nat) (B : Type) where
  | shade
  | endAt (b : B)
  | change (x y : Tree rank)
  | last (b : B)

/-- Terms for a simultaneous comparison problem. Every source node
    carries one colour, including nullary nodes. A stop symbol and
    list constructor are reserved for each test b. -/
inductive Raw (rank : S → Nat) (B : Type) where
  | ink (c : Shade)
  | mark (c d : Shade) (key : Stamp rank B)
  | ctor (g : S) (tag : Raw rank B) (xs : Fin (rank g) → Raw rank B)
  | cell (b : B) (tag head tail : Raw rank B)
  | stop (b : B) (c : Shade)
  | junk

open Raw

def paint (c : Shade) : Tree rank → Raw rank B
  | .node g args => ctor g (ink c) (fun i => paint c (args i))

def owner : Raw rank B → Option Shade
  | .ink c | .ctor _ (.ink c) _ | .cell _ (.ink c) .. | .stop _ c => some c
  | _ => none

theorem owner_paint (c) (x : Tree rank) : owner (paint (B := B) c x) = some c := by
  cases x; rfl

theorem paint_inj {c d} {x y : Tree rank} (e : paint (B := B) c x = paint d y) :
    c = d ∧ x = y := by
  induction x generalizing y with
  | node g xs ih =>
    cases y with
    | node f ys =>
      rw [paint,paint] at e
      cases (ctor.inj e).1
      exact ⟨ink.inj (ctor.inj e).2.1,congrArg (Tree.node g)
        (funext fun i => (ih i (congrFun (eq_of_heq (ctor.inj e).2.2) i)).2)⟩

abbrev Rules (rank : S → Nat) := Tree rank → Tree rank → Prop

/-- A single parallel step can contract a root or use independent
    steps at its children. -/
inductive Parallel (R : Rules rank) : Tree rank → Tree rank → Prop
  | root {x y} : R x y → Parallel R x y
  | stay (x) : Parallel R x x
  | children {g : S} {x y : Fin (rank g) → Tree rank} :
    (∀ i, Parallel R (x i) (y i)) → Parallel R (.node g x) (.node g y)

inductive Reach (R : Rules rank) : Tree rank → Tree rank → Prop
  | done (x) : Reach R x x
  | next {x y z} : Parallel R x y → Reach R y z → Reach R x z

def finish (goal : B → Shade → Raw rank B) (b : B) (c : Shade) :=
  cell b (ink c) (goal b c) (stop b c)

/-- Directed presentation of the edges before making comparisons
    symmetric. Each edge gives two ports with one common midpoint. -/
inductive Edge (R : Bool → Rules rank) (goal : B → Shade → Raw rank B) :
    Shade → Shade → Stamp rank B → Raw rank B → Raw rank B → Prop
  | shade {c d} : c ≠ d → adj c d → Edge R goal c d .shade (ink c) (ink d)
  | endAt {b c d} : c ≠ d → adj c d → Edge R goal c d (.endAt b) (stop b c) (stop b d)
  | change {c d x y} : step c d → R c.1 x y →
    Edge R goal c d (.change x y) (paint c x) (paint d y)
  | last {b c d} : step c d →
    Edge R goal c d (.last b) (finish goal b c) (stop b d)

def Port (R : Bool → Rules rank) (goal : B → Shade → Raw rank B)
    (c d : Shade) (key : Stamp rank B) (x : Raw rank B) :=
  ∃ l r, Edge R goal c d key l r ∧ (x = l ∨ x = r)

/-- One symmetric parallel comparison. Each edge has its own midpoint. -/
inductive Near (R : Bool → Rules rank) (goal : B → Shade → Raw rank B) :
    Raw rank B → Raw rank B → Prop
  | same (t) : Near R goal t t
  | shade {c d} : adj c d → Near R goal (ink c) (ink d)
  | endAt {b c d} : adj c d → Near R goal (stop b c) (stop b d)
  | change {c d x y} :
    step c d → R c.1 x y → Near R goal (paint c x) (paint d y)
  | reverse {c d x y} :
    step d c → R d.1 y x → Near R goal (paint c x) (paint d y)
  | last {b c d} : step c d → Near R goal (finish goal b c) (stop b d)
  | more {b c d} : step d c → Near R goal (stop b c) (finish goal b d)
  | byCtor {g a b} {xs ys : Fin (rank g) → Raw rank B} :
    Near R goal a b → (∀ i, Near R goal (xs i) (ys i)) →
    Near R goal (ctor g a xs) (ctor g b ys)
  | byCell {b u v x y s t} :
    Near R goal u v → Near R goal x y → Near R goal s t →
    Near R goal (cell b u x s) (cell b v y t)
  | marker {x c d key} : Port R goal c d key x → c ≠ d → adj c d → (owner x = some c ∨ owner x = some d) →
    Near R goal x (mark c d key)
  | unmark {x c d key} : Port R goal c d key x → c ≠ d → adj c d → (owner x = some c ∨ owner x = some d) →
    Near R goal (mark c d key) x

theorem step_adj {c d} (h : step c d) : adj c d := by simp [adj,h]

variable {R : Bool → Rules rank} {goal : B → Shade → Raw rank B}

theorem across {c d} (h : adj c d) (x : Tree rank) :
    Near R goal (paint c x) (paint d x) := by
  induction x with
  | node _ _ ih => exact .byCtor (.shade h) ih

theorem advance {c d} (h : step c d) {x y} (w : Parallel (R c.1) x y) :
    Near R goal (paint c x) (paint d y) := by
  induction w with
  | root r => exact .change h r
  | stay => exact across (step_adj h) _
  | children _ ih => exact .byCtor (.shade (step_adj h)) ih

end JCA.Designated.Tracks
