import Std

/- FSCD draft, lem:prefix, (2) ↔ (3). Coordinates are numbered in prefix
   order. Ground trees and patterns use the same ranked signature. -/
namespace JCA

variable {S H : Type} {rank : S → Nat} {n : Nat}

inductive Tree (rank : S → Nat) where
  | node (s : S) (args : Fin (rank s) → Tree rank)

inductive Pattern (rank : S → Nat) (H : Type) where
  | hole (p : H)
  | node (s : S) (args : Fin (rank s) → Pattern rank H)

namespace Pattern

def eval (θ : H → Tree rank) : Pattern rank H → Tree rank
  | .hole p => θ p
  | .node s args => .node s (fun j => eval θ (args j))

def occurs (p : H) : Pattern rank H → Prop
  | .hole q => p = q
  | .node _ args => ∃ j, occurs p (args j)

/-- Fixing the value of a pattern fixes every subtree at a hole. -/
theorem recover {θ φ : H → Tree rank} {p : H} {t : Pattern rank H}
    (atHole : occurs p t) (same : eval θ t = eval φ t) : θ p = φ p := by
  induction t with
  | hole q => cases (show p = q from atHole); exact same
  | node s args ih =>
    obtain ⟨j, hj⟩ := atHole
    simp only [eval, Tree.node.injEq, true_and] at same
    exact ih j hj (congrFun (eq_of_heq same) j)

theorem congr_eval {θ φ : H → Tree rank} (t : Pattern rank H)
    (same : ∀ p, occurs p t → θ p = φ p) : eval θ t = eval φ t := by
  induction t with
  | hole q => exact same q rfl
  | node s args ih =>
    simp only [eval, Tree.node.injEq, true_and]
    apply heq_of_eq
    funext j
    exact ih j (fun p hp => same p ⟨j, hp⟩)

end Pattern

open Pattern

variable (U : Fin n → Prop) (P : Fin n → Pattern rank H)

/-- The input tape x supplies the universal moves. At an existential
    position i the strategy can see only universal moves before i. -/
def Legal (play : (Fin n → Tree rank) → Fin n → Tree rank) : Prop :=
  (∀ x i, U i → play x i = x i) ∧
  (∀ x y i, ¬ U i → (∀ j, U j → j < i → x j = y j) → play x i = play y i)

def Wins : Prop :=
  ∃ play, Legal U play ∧ ∀ x, ∃ θ, ∀ i, play x i = eval θ (P i)

/-- Including earlier universals in the freshness test also enforces
    distinctness of their parameters. -/
def Fresh : Prop :=
  ∀ i, U i → ∃ p, P i = .hole p ∧ ∀ j, j < i → ¬ occurs p (P j)

theorem necessary (a b : Tree rank) (different : a ≠ b)
    (otherRoot : ∀ s, ∃ t : Tree rank, ∀ args, t ≠ .node s args)
    (win : Wins U P) : Fresh U P := by
  obtain ⟨play, ⟨copy, causal⟩, realizes⟩ := win
  intro i hi
  cases h : P i with
  | node s args =>
    obtain ⟨t, avoids⟩ := otherRoot s
    obtain ⟨θ, inst⟩ := realizes (fun _ => t)
    have eq := inst i
    rw [copy _ i hi, h] at eq
    exact (avoids _ eq).elim
  | hole p =>
    refine ⟨p, rfl, ?_⟩
    intro j lt occ
    let x : Fin n → Tree rank := fun _ => a
    let y : Fin n → Tree rank := fun k => if k = i then b else a
    have before (k : Fin n) (hk : k < i) : x k = y k := by
      simp [x, y, show k ≠ i by omega]
    have same : play x j = play y j := by
      by_cases hj : U j
      · rw [copy x j hj, copy y j hj, before j lt]
      · exact causal x y j hj (fun k _ hk => before k (by omega))
    obtain ⟨θ, hx⟩ := realizes x
    obtain ⟨φ, hy⟩ := realizes y
    have fixed := recover occ ((hx j).symm.trans (same.trans (hy j)))
    have clash := (hx i).trans (by simp only [h, eval, fixed] : eval θ (P i) = eval φ (P i))
    apply different
    simpa [copy _ i hi, x, y] using clash.trans (hy i).symm

/-- Assign a universal parameter its input. The caller can fix all
    remaining parameters arbitrarily, before seeing any inputs. -/
noncomputable def assign (ρ : H → Tree rank) (x : Fin n → Tree rank) (p : H) :
    Tree rank := by
  classical
  exact if h : ∃ i, U i ∧ P i = .hole p then x h.choose else ρ p

theorem legal_assign (fresh : Fresh U P) (ρ : H → Tree rank) :
    Legal U (fun x i => eval (assign U P ρ x) (P i)) := by
  classical
  constructor
  · intro x i hi
    obtain ⟨p, eq, unused⟩ := fresh i hi
    have h : ∃ j, U j ∧ P j = .hole p := ⟨i, hi, eq⟩
    obtain ⟨hj, ej⟩ := h.choose_spec
    have unique : h.choose = i := by
      rcases (show h.choose < i ∨ h.choose = i ∨ i < h.choose by omega) with lt | same | gt
      · exact (unused _ lt (by rw [ej]; exact rfl)).elim
      · exact same
      · obtain ⟨q, e, early⟩ := fresh _ hj
        exact (early i gt (by rw [eq, Pattern.hole.inj (e.symm.trans ej)]; exact rfl)).elim
    simp only [eq, eval, assign, dif_pos h, unique]
  · intro x y i hi before
    apply congr_eval
    intro p hp
    unfold assign
    split
    · rename_i h
      obtain ⟨hj, ej⟩ := h.choose_spec
      apply before _ hj
      rcases (show h.choose < i ∨ h.choose = i ∨ i < h.choose by omega) with lt | same | gt
      · exact lt
      · exact (hi (same ▸ hj)).elim
      · obtain ⟨q, e, early⟩ := fresh _ hj
        exact (early i gt (by rw [Pattern.hole.inj (e.symm.trans ej)]; exact hp)).elim
    · rfl

/-- A ground term and two distinct symbols suffice, regardless of arities. -/
theorem prefix_criterion (base : Tree rank) (s t : S) (distinct : s ≠ t) :
    Wins U P ↔ Fresh U P := by
  let a : Tree rank := .node s (fun _ => base)
  let b : Tree rank := .node t (fun _ => base)
  have diff : a ≠ b := fun h => distinct (Tree.node.inj h).1
  constructor
  · apply necessary U P a b diff
    intro u
    by_cases h : s = u
    · exact ⟨b, fun _ he => distinct (h.trans (Tree.node.inj he).1.symm)⟩
    · exact ⟨a, fun _ he => h (Tree.node.inj he).1⟩
  · intro fresh
    exact ⟨_, legal_assign U P fresh (fun _ => base),
      fun x => ⟨assign U P (fun _ => base) x, fun _ => rfl⟩⟩

/-- Specializing nuisance parameters at a witness preserves that very
    instance. D can be a single premise or a conjunction of premises. -/
theorem specialize (fresh : Fresh U P) (D : (Fin n → Tree rank) → Prop)
    (ρ : H → Tree rank) (witness : D (fun i => eval ρ (P i))) :
    let play := fun x i => eval (assign U P ρ x) (P i)
    Legal U play ∧ (∃ x, D (play x)) ∧ (∀ x, ∃ θ, ∀ i, play x i = eval θ (P i)) := by
  let x := fun i => eval ρ (P i)
  have keep : assign U P ρ x = ρ := by
    funext p
    unfold assign
    split
    · rename_i h
      simp only [x, h.choose_spec.2, eval]
    · rfl
  exact ⟨legal_assign U P fresh ρ, ⟨x, by simp only [keep]; exact witness⟩,
    fun x => ⟨assign U P ρ x, fun _ => rfl⟩⟩

namespace Examples

-- Thesis review 1, Proposition A.11. Under ∃x ∀h ∃v, replacing v by h
-- in x = f(v) lets the later input determine the first move.
def arity (s : Bool) : Nat := if s then 1 else 0
def base : Tree arity := .node false (fun j => nomatch j)
def universal (i : Fin 3) : Prop := i = 1
def tuple (replace : Bool) (i : Fin 3) : Pattern arity Bool :=
  if i = 0 then .node true (fun _ => .hole replace) else .hole (i == 1)

theorem substitution_breaks_prefix :
    Wins universal (tuple false) ∧ ¬ Wins universal (tuple true) := by
  rw [prefix_criterion _ _ base true false (by decide),
      prefix_criterion _ _ base true false (by decide)]
  constructor
  · intro i hi
    change i = 1 at hi
    subst i
    refine ⟨true, rfl, ?_⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    rintro ⟨_, eq⟩
    cases (show true = false from eq)
  · intro fresh
    obtain ⟨p, eq, early⟩ := fresh 1 rfl
    have : true = p := Pattern.hole.inj (show Pattern.hole (rank := arity) true = .hole p from eq)
    subst p
    exact early 0 (by decide) ⟨⟨0, by decide⟩, rfl⟩

end Examples
end JCA
