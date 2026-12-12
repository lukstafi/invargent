import JCA.Certificate.Bounds

namespace JCA.Certificate
open Pattern

variable {S : Type} {rank : S → Nat} {n : Nat}

def pick : List Nat → Term rank n → Term rank n
  | [], t => t
  | _ :: _, .hole x => .hole x
  | i :: ds, .node g args =>
    if h : i < rank g then pick ds (args ⟨i,h⟩) else .node g args

@[simp] theorem pick_node {g : S} (args : Fin (rank g) → Term rank n)
    (i : Fin (rank g)) (ds : List Nat) :
    pick (i.val :: ds) (node g args) = pick ds (args i) := by
  simp [pick,i.isLt]

theorem pick_scope {x : Fin n} {p : Term rank n} {ds : List Nat}
    (h : occurs x (pick ds p)) : occurs x p := by
  induction ds generalizing p with
  | nil => exact h
  | cons i ds ih =>
    cases p with
    | hole => exact h
    | node g args =>
      rw [pick] at h
      split at h
      · exact ⟨_,ih h⟩
      · exact h

/-- A nonempty segment between consecutive marked values. No proper
    internal vertex is marked. We allow several occurrences of a value. -/
inductive Segment (mark : Tree rank → Prop) :
    Tree rank → List Nat → Tree rank → Prop where
  | child {g : S} (args : Fin (rank g) → Tree rank) (i : Fin (rank g))
      (final : mark (args i)) : Segment mark (.node g args) [i.val] (args i)
  | more {g : S} (args : Fin (rank g) → Tree rank) (i : Fin (rank g))
      (skip : ¬ mark (args i)) {ds w} (rest : Segment mark (args i) ds w) :
      Segment mark (.node g args) (i.val :: ds) w

variable {mark : Tree rank → Prop} {v w : Tree rank} {ds : List Nat}

namespace Segment

theorem marked (s : Segment mark v ds w) : mark w := by
  induction s <;> assumption

theorem shorter (s : Segment mark v ds w) : w.depth < v.depth := by
  induction s with
  | child args i => exact Tree.shallower args i
  | more args i _ _ ih => exact Nat.lt_trans ih (Tree.shallower args i)

theorem singleton {g : S} {xs : Fin (rank g) → Tree rank}
    (s : Segment mark (.node g xs) ds w) (all : ∀ i, mark (xs i)) :
    ∃ i : Fin (rank g), ds = [i.val] := by
  cases s with
  | child _ i => exact ⟨i,rfl⟩
  | more _ i skip => exact (skip (all i)).elim

theorem unary (monadic : ∀ g, rank g ≤ 1) (s : Segment mark v ds w)
    {es : List Nat} {z} (other : Segment mark v es z) : ds = es := by
  induction s generalizing es z with
  | @child g xs i last =>
    have eq (j : Fin (rank g)) : j = i := by have := monadic g; omega
    cases other with
    | child _ j => rw [eq j]
    | more _ j skip => exact (skip (by rw [eq j]; exact last)).elim
  | @more g xs i skip ds w rest ih =>
    have eq (j : Fin (rank g)) : j = i := by have := monadic g; omega
    cases other with
    | child _ j last => exact (skip (by rwa [eq j] at last)).elim
    | more _ j _ tail =>
      have h := eq j
      subst j
      rw [ih tail]

/-- All variables have marked values. Hence a segment starting at a
    constructor cannot encounter a hole before it reaches its endpoint.
    This discharges the alignment condition of the earlier projection. -/
theorem aligned (η : Inputs rank n) (inputs : ∀ x, mark (η x))
    (s : Segment mark v ds w) {p : Term rank n} (value : p.eval η = v)
    (root : ∀ x, p ≠ .hole x) :
    (pick ds p).eval η = w ∧
      ∀ σ : Bodies rank n, pick ds (p.sub σ) = (pick ds p).sub σ := by
  induction s generalizing p with
  | @child g xs i last =>
    cases p with
    | hole x => exact (root x rfl).elim
    | node f args =>
      have eq := (Tree.node.inj value).1
      subst f
      have children := eq_of_heq (Tree.node.inj value).2
      subst xs
      simp [pick,sub,i.isLt]
  | @more g xs i skip ds w rest ih =>
    cases p with
    | hole x => exact (root x rfl).elim
    | node f args =>
      have eq := (Tree.node.inj value).1
      subst f
      have children := eq_of_heq (Tree.node.inj value).2
      subst xs
      have notHole (x) (h : args i = .hole x) : False := by
        apply skip
        change mark ((args i).eval η)
        rw [h,eval]
        exact inputs x
      simp only [sub,pick_node]
      exact ih rfl notHole

end Segment
end JCA.Certificate
