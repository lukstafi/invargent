import JCA.LowerRun.Compact

namespace JCA.LowerRun
open Words
variable {A X : Type} [DecidableEq X]

/-- Names receive their first occurrence index. Capping the scan makes
    the result type depend only on the supplied bound. -/
def locate (xs : List X) (k : Nat) (x : X) : Fin (k+1) :=
  ⟨min (xs.idxOf x) k,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

theorem idx_read {xs : List X} {x : X} (h : x ∈ xs) : xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases e : a = x
    · subst a
      simp
    · simp [List.idxOf_cons,beq_false_of_ne e,ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))]

theorem found {xs : List X} {x : X} (h : x ∈ xs) :
    xs[(locate xs xs.length x).val]? = some x := by
  simp only [locate,Nat.min_eq_left (Nat.le_of_lt (List.idxOf_lt_length h))]
  exact idx_read h

def lookup (gs : List (Gate A X)) :=
  let xs := Gate.support gs
  locate xs xs.length

theorem faithful (gs : List (Gate A X)) : Faithful gs (lookup gs) := by
  intro x h y m eq
  have a := found h
  unfold lookup at eq
  rw [eq,found m] at a
  exact (Option.some.inj a).symm

namespace Meter

/-- Prepend at most three names and maintain the list length. The
    constant covers the two tags, construction and traversal of the
    short prefix, its length, the addition and the resulting pair. -/
def collect : (gs : List (Gate A X)) →
    DAG.Run (Gate.support gs,(Gate.support gs).length) (24*gs.length + 3)
  | [] => ⟨([],0),3,rfl,Nat.le_refl _⟩
  | g :: gs =>
    let t := collect gs
    let ns := g.names
    ⟨(ns ++ t.result.1,ns.length + t.result.2),t.ticks+24,
      by rw [t.correct]; simp [Gate.support,ns],
      by have := t.bound; rw [List.length_cons]; omega⟩

/-- Each nonterminal step tests for a cons, compares two names,
    branches, and increments an index if it continues. -/
def seek (x : X) : (xs : List X) → DAG.Run (xs.idxOf x) (4*xs.length+1)
  | [] => DAG.Run.unit 0
  | a :: xs =>
    if h : a = x then
      ⟨0,3,by subst a; simp,by rw [List.length_cons]; omega⟩
    else
      let t := seek x xs
      ⟨t.result+1,t.ticks+4,by rw [t.correct]; simp [List.idxOf_cons,beq_false_of_ne h],
        by have := t.bound; rw [List.length_cons]; omega⟩

def find (xs : List X) (k : Nat) (le : xs.length ≤ k) (x : X) :
    DAG.Run (locate xs k x) (4*k+3) :=
  let t := seek x xs
  ⟨⟨min t.result k,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩,t.ticks+2,
    by rw [t.correct]; rfl,by have := t.bound; omega⟩

end Meter
end JCA.LowerRun
