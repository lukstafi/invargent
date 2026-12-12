import InvarGenT.Generation

namespace InvarGenT.Controls
open Formula Pat.Examples

def empty : Env := fun _ _ => False
def plain : Invariant := fun _ => True

def single (p : Pat) (m : Nat) (l r : Fin m → Expr) (e : Expr) :=
  Expr.abs (n := 1) (fun _ => p) (fun _ => m) (fun _ => l) (fun _ => r) (fun _ => e)

def negative (t : Ty) :=
  gen plain true empty (single (unpack 0) 0 Fin.elim0 Fin.elim0 .reject) (.arr t .bool)

/-- The scrutinee type rules out the arm. The very same constructor has
    a legal instance, so its guard alone cannot justify rejection. -/
theorem mismatch :
    (negative .bool).Holds ∧ ¬ (negative (.data 0 [] [0])).Holds := by
  simp [negative, single, gen, clauseGoal, unpack, Pat.up, pack, Facts, plain]
  refine ⟨_, fun _ => [(0, .int 0)], rfl, fun _ => rfl, ?_⟩
  exact fun _ _ _ _ i => Fin.elim0 i

-- This arm can never fire. Pack gives 0 ≤ m and the guard asks m ≤ -1.
def guarded (cut : Int) :=
  gen plain true empty
    (single (unpack 0) 1 (fun _ => .var 0) (fun _ => .lit cut) .reject)
    (.arr (.data 0 [] [0]) .bool)

theorem guard_boundary (cut : Int) : (guarded cut).Holds ↔ cut < 0 := by
  simp [guarded, single, gen, clauseGoal, unpack, Pat.up, pack, Facts, plain,
    Env.extend, empty, gather]
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, i, hi⟩ :=
      h [(0, .int 0)] (fun _ => [(0, .int 0)]) rfl (fun _ => rfl)
    have ea : a i = 0 := Ty.int.inj (ha i)
    rw [hb i, ← ea]
    exact hi
  · intro h Δ fields eq binds
    rw [eq, binds 0]
    exact ⟨fun _ => 0, fun _ => rfl, fun _ => cut, fun _ => rfl, 0, h⟩

-- An empty scheme would let even reject through the universal body check.
theorem empty_scheme :
    ¬ (gen plain false empty
      (.letRec 0 (fun _ => False) (.var 1) (.lit 0)) (.int 0)).Holds := by
  simp [gen]

-- A recursive identity can be used at two different indices.
def identityFn := single (.bind 0) 0 Fin.elim0 Fin.elim0 (.var 0)
def identityScheme : Scheme := fun t => ∃ u, t = .arr u u

theorem poly_identity :
    (gen plain false empty
      (.letRec 1 identityScheme identityFn
        (.add (.app (.var 1) (.lit 2)) (.app (.var 1) (.lit 3))))
      (.int 5)).Holds := by
  simp [gen, identityFn, identityScheme, single, Expr.RecValue, clauseGoal,
    Pat.down, Pat.up, Facts, plain, Env.push, Env.extend, empty]
  refine ⟨fun a => ⟨a, a, ⟨rfl,rfl⟩, .bind _ _, Fin.elim0, ?_, Fin.elim0, ?_, fun _ => rfl⟩,
    .arr .bool .bool, .bool, rfl⟩ <;> exact fun i => Fin.elim0 i

end InvarGenT.Controls
