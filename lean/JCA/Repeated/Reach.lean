import JCA.Repeated.Rules

namespace JCA.Repeated.Rules
open Binary

variable {G : Type} {L : Layout (G ⊕ Unit)} {k : Nat} (R : Rules L k)

/-- One application of a rule at a single address. -/
inductive Step : Ground L → Ground L → Prop where
  | rule (i : Fin k) : Step (R.left i) (R.right i)
  | inside {g : G} {xs ys : Fin (rank L g) → Ground L} (i : Fin (rank L g))
      (child : Step (xs i) (ys i)) (others : ∀ j, j ≠ i → xs j = ys j) :
      Step (.node g xs) (.node g ys)

inductive Steps : Ground L → Ground L → Prop where
  | done (s) : Steps s s
  | next {s t v} : Step R s t → Steps t v → Steps s v

variable {R} {s t v : Ground L}

theorem Step.reachable (one : R.Step s t) : R.Reach s t := by
  induction one with
  | rule i => exact .rule i
  | inside i _ same ih =>
    apply Reach.node
    intro j
    by_cases eq : j = i
    · subst j; exact ih
    · rw [same j eq]; exact .refl _

theorem Steps.reachable (path : R.Steps s t) : R.Reach s t := by
  induction path with
  | done => exact .refl _
  | next one _ ih => exact .trans one.reachable ih

theorem Steps.chain (a : R.Steps s t) (b : R.Steps t v) : R.Steps s v := by
  induction a with
  | done => exact b
  | next one _ ih => exact .next one (ih b)

theorem Steps.atChild (path : R.Steps s t) {g : G}
    (xs : Fin (rank L g) → Ground L) (i : Fin (rank L g)) :
    R.Steps (.node g fun j => if j = i then s else xs j)
      (.node g fun j => if j = i then t else xs j) := by
  induction path with
  | done => exact .done _
  | next one _ ih =>
    refine .next (.inside i ?_ ?_) ih
    · simpa using one
    · intro j ne; simp [ne]

theorem Steps.node {g : G} {xs ys : Fin (rank L g) → Ground L}
    (all : ∀ i, R.Steps (xs i) (ys i)) : R.Steps (.node g xs) (.node g ys) := by
  let stage := fun (j : Nat) (i : Fin (rank L g)) => if i.val < j then ys i else xs i
  have run (j : Nat) (small : j ≤ rank L g) : R.Steps (.node g xs) (.node g (stage j)) := by
    induction j with
    | zero =>
      have eq : stage 0 = xs := by funext z; simp [stage]
      rw [eq]; exact .done _
    | succ j ih =>
      let i : Fin (rank L g) := ⟨j,small⟩
      have lift := (all i).atChild (g := g) (stage j) i
      have a : (fun z => if z = i then xs i else stage j z) = stage j := by
        funext z
        split
        · rename_i eq; subst z; simp [stage,i]
        · rfl
      have b : (fun z => if z = i then ys i else stage j z) = stage (j+1) := by
        funext z
        split
        · rename_i eq; subst z; simp [stage,i]
        · rename_i ne
          have diff : z.val ≠ j := fun eq => ne (Fin.ext eq)
          simp only [stage,show z.val < j+1 ↔ z.val < j by omega]
      rw [a,b] at lift
      exact (ih (by omega)).chain lift
  have eq : stage (rank L g) = ys := by
    funext i; simp [stage,i.isLt]
  simpa only [eq] using run (rank L g) (Nat.le_refl _)

theorem Reach.steps (p : R.Reach s t) : R.Steps s t := by
  induction p with
  | refl => exact .done _
  | rule i => exact .next (.rule i) (.done _)
  | trans _ _ ih jh => exact ih.chain jh
  | node _ _ ih => exact .node ih

theorem reach_iff : R.Reach s t ↔ R.Steps s t := ⟨Reach.steps,Steps.reachable⟩

end JCA.Repeated.Rules
