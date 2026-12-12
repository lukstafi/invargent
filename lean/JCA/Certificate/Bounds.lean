import JCA.Strategy

namespace JCA
variable {S X : Type} {rank : S → Nat} {n : Nat}

def Tree.depth : Tree rank → Nat
  | .node _ args => (List.ofFn (fun i => depth (args i))).foldr max 0 + 1

theorem max_le {xs : List Nat} {k : Nat} (h : ∀ v ∈ xs, v ≤ k) :
    xs.foldr max 0 ≤ k := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact Nat.max_le.mpr ⟨h _ (.head _),ih fun v hv => h v (.tail _ hv)⟩

theorem le_max {x : Nat} {xs : List Nat} (mem : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih tail) (Nat.le_max_right ..)

theorem Tree.depth_le {g : S} {args : Fin (rank g) → Tree rank} {k : Nat}
    (all : ∀ i, (args i).depth ≤ k) : (Tree.node g args).depth ≤ k+1 := by
  rw [depth]
  apply Nat.succ_le_succ
  apply max_le
  intro v mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  exact all i

theorem Tree.shallower {g : S} (args : Fin (rank g) → Tree rank) (i : Fin (rank g)) :
    (args i).depth < (Tree.node g args).depth := by
  rw [depth]
  exact Nat.lt_succ_of_le (le_max (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem Walk.short {p q u : Pattern rank X} {ds : List Nat} {x : X}
    (w : Walk p q ds x u) (η : X → Tree rank) : ds.length < (p.eval η).depth := by
  induction w with
  | left | right =>
    cases p' : Pattern.eval η _ with
    | node => simp [Tree.depth]
  | @down g xs ys i ds x u _ ih =>
    exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt ih)
      (Tree.shallower (g := g) (fun j => (xs j).eval η) i)

namespace Certificate
open Pattern
abbrev Term (rank : S → Nat) (n : Nat) := Pattern rank (Fin n)
abbrev Bodies (rank : S → Nat) (n : Nat) := Fin n → Term rank n
abbrev Inputs (rank : S → Nat) (n : Nat) := Fin n → Tree rank

/-- A list of nodes closed under children. Edges are acyclic because
    evaluating under a fixed assignment strictly decreases depth along
    each edge. Duplicates only weaken a bound on the list's length. -/
def Closed (ts : List (Pattern rank X)) :=
  ∀ {g : S} {args : Fin (rank g) → Pattern rank X}, node g args ∈ ts → ∀ i, args i ∈ ts

def Contains (ts : List (Pattern rank X)) (D : Constraint rank X) :=
  ∀ e ∈ D, e.lhs ∈ ts ∧ e.rhs ∈ ts

structure Written (D C : Constraint rank X) where
  nodes : List (Pattern rank X)
  closed : Closed nodes
  premise : Contains nodes D
  goal : Contains nodes C

def Small (B : Bodies rank n) (k : Nat) :=
  ∃ ts, Closed ts ∧ (∀ i, B i ∈ ts) ∧ ts.length ≤ k

/-- An active assignment, and relevance at every active assignment. -/
structure Good (U : Fin n → Prop) (D C : Constraint rank (Fin n))
    (B : Bodies rank n) (η : Inputs rank n) : Prop where
  scope : Strategy U B
  active : Holds (D.map (Eqn.map B)) η
  relevance : ∀ θ, Holds (D.map (Eqn.map B)) θ → Holds (C.map (Eqn.map B)) θ

theorem good_iff (A : Alphabet rank) (U : Fin n → Prop)
    (D C : Constraint rank (Fin n)) :
    HasPrefixAnswer U (fun _ : Unit => D) (fun _ => C) ↔ ∃ B η, Good U D C B η := by
  rw [term_strategy _ A]
  simp only [Checks,← check_iff A]
  constructor
  · rintro ⟨B,s,⟨η,w⟩,h⟩; exact ⟨B,η,s,w,h⟩
  · rintro ⟨B,η,h⟩; exact ⟨B,h.scope,⟨η,h.active⟩,h.relevance⟩

/-- Constant used when all children of a term can be discarded. -/
structure Zero (rank : S → Nat) where
  letter : S
  nullary : rank letter = 0

theorem has_zero (base : Tree rank) : Nonempty (Zero rank) := by
  induction base with
  | node g args ih =>
    by_cases h : rank g = 0
    · exact ⟨g,h⟩
    · exact ih ⟨0,Nat.pos_of_ne_zero h⟩

def Zero.term (z : Zero rank) : Pattern rank X :=
  node z.letter (fun i => False.elim (by have h := i.isLt; have eq := z.nullary; omega))

theorem Zero.depth (z : Zero rank) (θ : X → Tree rank) :
    (z.term.eval θ).depth ≤ 1 := by
  apply Tree.depth_le (k := 0)
  intro i
  have h := i.isLt
  have eq := z.nullary
  omega

end Certificate
end JCA
