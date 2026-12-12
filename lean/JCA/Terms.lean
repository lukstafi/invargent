import Prefix

namespace JCA
variable {S X Y Z : Type} {rank : S → Nat}

def Tree.nodes : Tree rank → Nat
  | .node _ args => (List.ofFn (fun i => nodes (args i))).sum + 1

theorem in_sum {a : Nat} {xs : List Nat} (mem : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | h
    · omega
    · have := ih h; omega

theorem Tree.smaller {g : S} (args : Fin (rank g) → Tree rank) (i : Fin (rank g)) :
    (args i).nodes < (Tree.node g args).nodes := by
  rw [nodes]
  exact Nat.lt_succ_of_le (in_sum (List.mem_ofFn.mpr ⟨i,rfl⟩))

namespace Pattern

def sub (σ : X → Pattern rank Y) : Pattern rank X → Pattern rank Y
  | .hole x => σ x
  | .node s args => .node s (fun i => sub σ (args i))

@[simp] theorem sub_id (p : Pattern rank X) : p.sub hole = p := by
  induction p <;> simp_all [sub]

theorem sub_sub (p : Pattern rank X) (σ : X → Pattern rank Y) (τ : Y → Pattern rank Z) :
    (p.sub σ).sub τ = p.sub (fun x => (σ x).sub τ) := by
  induction p <;> simp_all [sub]

theorem eval_sub (p : Pattern rank X) (σ : X → Pattern rank Y) (θ : Y → Tree rank) :
    (p.sub σ).eval θ = p.eval (fun x => (σ x).eval θ) := by
  induction p <;> simp_all [sub, eval]

theorem congr_sub {σ τ : X → Pattern rank Y} (p : Pattern rank X)
    (same : ∀ x, occurs x p → σ x = τ x) : p.sub σ = p.sub τ := by
  induction p with
  | hole x => exact same x rfl
  | node g args ih =>
    rw [sub, sub]
    congr 1
    funext j; exact ih j (fun x hx => same x ⟨j,hx⟩)

theorem occurs_sub (p : Pattern rank X) (σ : X → Pattern rank Y) (y : Y) :
    occurs y (p.sub σ) ↔ ∃ x, occurs x p ∧ occurs y (σ x) := by
  induction p with
  | hole => simp [sub, occurs]
  | node g args ih =>
    simp only [sub, occurs, ih]
    constructor
    · rintro ⟨i,x,h,a⟩; exact ⟨x,⟨i,h⟩,a⟩
    · rintro ⟨x,⟨i,h⟩,a⟩; exact ⟨i,x,h,a⟩

def vars : Pattern rank X → List X
  | .hole x => [x]
  | .node _ args => (List.ofFn (fun i => vars (args i))).flatten

@[simp] theorem mem_vars (p : Pattern rank X) (x : X) : x ∈ p.vars ↔ occurs x p := by
  induction p with
  | hole => simp [vars, occurs]
  | node g args ih =>
    simp only [vars, List.mem_flatten, List.mem_ofFn, occurs]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,mem⟩; exact ⟨i,(ih i).mp mem⟩
    · rintro ⟨i,h⟩; exact ⟨_,⟨i,rfl⟩,(ih i).mpr h⟩

theorem occurs_size {p : Pattern rank X} {x : X} (h : occurs x p) (θ : X → Tree rank) :
    (θ x).nodes ≤ (p.eval θ).nodes := by
  induction p with
  | hole y => cases (show x = y from h); exact Nat.le_refl _
  | node g args ih =>
    obtain ⟨i,hi⟩ := h
    exact Nat.le_trans (ih i hi) (Nat.le_of_lt (Tree.smaller (g := g)
      (fun j => (args j).eval θ) i))

def lift : Tree rank → Pattern rank X
  | .node g args => .node g (fun i => lift (args i))

@[simp] theorem eval_lift (t : Tree rank) (θ : X → Tree rank) : (lift t).eval θ = t := by
  induction t <;> simp_all [lift,eval]

@[simp] theorem sub_lift (t : Tree rank) (σ : X → Pattern rank Y) :
    (lift t).sub σ = lift t := by
  induction t <;> simp_all [lift,sub]

@[simp] theorem no_lift (t : Tree rank) (x : X) : ¬ occurs x (lift t) := by
  induction t <;> simp_all [lift,occurs]

end Pattern

/-- The nontriviality assumption throughout the FSCD draft. -/
structure Alphabet (rank : S → Nat) where
  base : Tree rank
  first : S
  second : S
  diff : first ≠ second

theorem Alphabet.avoid (A : Alphabet rank) (g : S) :
    ∃ t : Tree rank, ∀ args, t ≠ .node g args := by
  by_cases h : A.first = g
  · exact ⟨.node A.second (fun _ => A.base),fun _ eq =>
      A.diff (h.trans (Tree.node.inj eq).1.symm)⟩
  · exact ⟨.node A.first (fun _ => A.base),fun _ eq => h (Tree.node.inj eq).1⟩

/-- FSCD lem:unif (2). A disagreement at a variable versus a constructor
    can be exposed by changing the root, even when the variable recurs. -/
theorem Pattern.separate (A : Alphabet rank) {p q : Pattern rank X}
    (same : ∀ θ, p.eval θ = q.eval θ) : p = q := by
  classical
  induction p generalizing q with
  | hole x =>
    cases q with
    | hole y =>
      by_cases h : x = y
      · rw [h]
      let θ : X → Tree rank := fun z =>
        .node (if z = x then A.first else A.second) (fun _ => A.base)
      have eq := (Tree.node.inj (show θ x = θ y from same θ)).1
      exact (A.diff (by simpa [Ne.symm h] using eq)).elim
    | node g args =>
      obtain ⟨t,ne⟩ := A.avoid g
      exact (ne _ (same (fun _ => t))).elim
  | node g args ih =>
    cases q with
    | hole y =>
      obtain ⟨t,ne⟩ := A.avoid g
      exact (ne _ (same (fun _ => t)).symm).elim
    | node f bs =>
      have root := (Tree.node.inj (same (fun _ => A.base))).1
      subst f
      congr 1
      funext i
      apply ih i
      intro θ
      exact congrFun (eq_of_heq (Tree.node.inj (same θ)).2) i

structure Eqn (rank : S → Nat) (X : Type) where
  lhs : Pattern rank X
  rhs : Pattern rank X

abbrev Constraint (rank : S → Nat) (X : Type) := List (Eqn rank X)

def Eqn.map (σ : X → Pattern rank Y) (e : Eqn rank X) : Eqn rank Y :=
  ⟨e.lhs.sub σ, e.rhs.sub σ⟩

def Holds (D : Constraint rank X) (θ : X → Tree rank) :=
  ∀ e ∈ D, e.lhs.eval θ = e.rhs.eval θ

def Unifies (D : Constraint rank X) (σ : X → Pattern rank Y) :=
  ∀ e ∈ D, e.lhs.sub σ = e.rhs.sub σ

theorem holds_map (D : Constraint rank X) (σ : X → Pattern rank Y) (θ : Y → Tree rank) :
    Holds (D.map (Eqn.map σ)) θ ↔ Holds D (fun x => (σ x).eval θ) := by
  simp [Holds, Eqn.map, Pattern.eval_sub]

theorem unifies_map (D : Constraint rank X) (σ : X → Pattern rank Y)
    (τ : Y → Pattern rank Z) :
    Unifies (D.map (Eqn.map σ)) τ ↔ Unifies D (fun x => (σ x).sub τ) := by
  simp [Unifies, Eqn.map, Pattern.sub_sub]

theorem Unifies.instances {D : Constraint rank X} {σ : X → Pattern rank Y}
    (h : Unifies D σ) (θ : Y → Tree rank) : Holds D (fun x => (σ x).eval θ) := by
  intro e mem
  rw [← Pattern.eval_sub, ← Pattern.eval_sub, h e mem]

end JCA
