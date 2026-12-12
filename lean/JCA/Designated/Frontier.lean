import JCA.Designated.Enumerate
import JCA.Certificate.Inspect

namespace JCA.Designated.Frontier
open Pattern Certificate Decision

variable {S : Type} {rank : S → Nat} {n : Nat}

inductive Made (A : Term rank n → Prop) : Term rank n → Prop
  | leaf {t} (available : A t) : Made A t
  | node {g : S} {args : Fin (rank g) → Term rank n}
      (children : ∀ i, Made A (args i)) : Made A (.node g args)

variable {A B : Term rank n → Prop} {t u : Term rank n}

theorem Made.compose (m : Made A t) (f : ∀ p, A p → Made B p) : Made B t := by
  induction m with
  | leaf h => exact f _ h
  | node _ ih => exact .node ih

theorem Made.occ (m : Made A t) {i} (h : occurs i t) : ∃ p, A p ∧ occurs i p := by
  induction m with
  | leaf yes => exact ⟨_,yes,h⟩
  | node _ ih =>
    obtain ⟨i,o⟩ := h
    exact ih i o

theorem Made.shrink (z : Zero rank) (marks : List (Term rank n)) (m : Made A t) :
    Made (fun v => ∃ p, A p ∧ Generators.shrink z marks p = v)
      (Generators.shrink z marks t) := by
  induction m with
  | leaf h => exact .leaf ⟨_,h,rfl⟩
  | node _ ih =>
    rw [Generators.shrink]
    split
    · exact .node ih
    · exact .node fun i => (Generators.no_child (n := n) z rfl i).elim

theorem Made.substitute (σ : Bodies rank n) (m : Made A t) :
    Made (fun v => ∃ p, A p ∧ p.sub σ = v) (t.sub σ) := by
  induction m with
  | leaf yes => exact .leaf ⟨_,yes,rfl⟩
  | node _ ih => exact .node ih

theorem shorter {g : S} (args : Fin (rank g) → Term rank n) (i) :
    height (args i) < height (node g args) :=
  Nat.lt_succ_of_le (le_max (List.mem_ofFn.mpr ⟨i,rfl⟩))

/-- Stop at the first mark, including the root. -/
inductive Stop (M : List (Term rank n)) : Term rank n → Term rank n → Prop
  | here {t} (hit : t ∈ M) : Stop M t t
  | next {g : S} {args : Fin (rank g) → Term rank n} {u}
      (miss : node g args ∉ M) (i) (rest : Stop M (args i) u) : Stop M (node g args) u

/-- A frontier always lies strictly below its start, even when the
    starting value is itself a generator for some other construction. -/
inductive Below (M : List (Term rank n)) : Term rank n → Term rank n → Prop
  | child {g : S} {args : Fin (rank g) → Term rank n} {u}
      (i) (rest : Stop M (args i) u) : Below M (node g args) u

variable {M : List (Term rank n)}

theorem Stop.bound (h : Stop M t u) : height u ≤ height t ∧ u ∈ M := by
  induction h with
  | here hit => exact ⟨Nat.le_refl _,hit⟩
  | next _ i _ ih => exact ⟨Nat.le_trans ih.1 (Nat.le_of_lt (shorter _ i)),ih.2⟩

theorem Below.bound (h : Below M t u) : height u < height t ∧ u ∈ M := by
  cases h with
  | child i rest => exact ⟨Nat.lt_of_le_of_lt rest.bound.1 (shorter _ i),rest.bound.2⟩

theorem Stop.preserve (h : Stop M t u) (inside : ∀ p, A p → p ∈ M)
    (made : Made A t) : Made A u := by
  induction h with
  | here => exact made
  | next miss i _ ih =>
    cases made with
    | leaf yes => exact (miss (inside _ yes)).elim
    | node child => exact ih (child i)

theorem Below.preserve (h : Below M t u) (inside : ∀ p, A p → p ∈ M)
    (made : Made A t) (build : ¬ A t) : Made A u := by
  cases h with
  | child i rest =>
    cases made with
    | leaf yes => exact (build yes).elim
    | node children => exact rest.preserve inside (children i)

theorem Stop.make (holes : ∀ i, hole i ∈ M) (t : Term rank n) : Made (Stop M t) t := by
  classical
  induction t with
  | hole i => exact .leaf (.here (holes i))
  | node g args ih =>
    by_cases hit : node g args ∈ M
    · exact .leaf (.here hit)
    · exact .node fun i => (ih i).compose (fun _ h => .leaf (.next hit i h))

theorem Below.make (holes : ∀ i, hole i ∈ M) {g : S} (args : Fin (rank g) → Term rank n) :
    Made (Below M (node g args)) (node g args) :=
  .node fun i => (Stop.make holes (args i)).compose (fun _ h => .leaf (.child i h))

end JCA.Designated.Frontier
