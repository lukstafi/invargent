import InvarGenT.Multi.Search

namespace InvarGenT.Lattice.Multi.System
variable {α : Type} {S : System α} {a b c : Bits α} {xs : List α}

/-- Every violated comparison has at most one immediate repair. -/
def Deterministic (S : System α) :=
  ∀ a r, r ∈ S.rules → r.violated a → (r.rhs.repair a).length ≤ 1

/-- Width at most one is a syntactic certificate. It allows arbitrary
    positive formulas in the antecedent and conjunctions in the response.
    Disjunctions with a fixed Boolean side add no width. -/
def horn (S : System α) := S.rules.all (fun r => decide (r.rhs.width ≤ 1))

theorem deterministic (h : S.horn) : S.Deterministic := by
  intro a r mem _
  have bound : r.rhs.width ≤ 1 := of_decide_eq_true (List.all_eq_true.mp h _ mem)
  exact Nat.le_trans (r.rhs.repair_width a) bound

private theorem only {l : List α} {x y : α} (small : l.length ≤ 1) (mx : x ∈ l)
    (my : y ∈ l) : x = y := by
  cases l with
  | nil => contradiction
  | cons z l =>
    cases l with
    | nil => exact (List.mem_singleton.mp mx).trans (List.mem_singleton.mp my).symm
    | cons => simp at small

variable [DecidableEq α]

theorem explore_least (d : S.Deterministic) (le : a.Below c) (model : S.Models c)
    {n : Nat} (ok : S.explore n a = some b) : b.Below c := by
  induction n generalizing a with
  | zero =>
    cases eq : S.bad a <;> simp [explore,eq] at ok
    exact ok ▸ le
  | succ n ih =>
    rw [explore] at ok
    cases eq : S.bad a with
    | none => rw [eq] at ok; cases ok; exact le
    | some r =>
      rw [eq] at ok
      obtain ⟨x,m,next⟩ := picked ok
      obtain ⟨mem,bad⟩ := failed eq
      obtain ⟨y,my,yes⟩ := Rule.progress le bad (model _ mem)
      have same := only (d a r mem bad) m my
      exact ih (Bits.after le (same.symm ▸ yes)) next

theorem least (d : S.Deterministic) (ok : S.solve xs = some b) (model : S.Models c) :
    b.Below c :=
  explore_least d (fun _ no => by contradiction) model ok

def downward (S : System α) (xs : List α) := Bits.flip <$> S.dual.solve xs

theorem downward_sound (ok : S.downward xs = some b) : S.Models b := by
  obtain ⟨f,yes,rfl⟩ := Option.map_eq_some.mp (show Bits.flip <$> S.dual.solve xs = some b from ok)
  exact (S.dual_iff f).mp (sound yes)

theorem downward_complete (cover : S.dual.Covered xs) :
    (S.downward xs).isSome ↔ ∃ a, S.Models a := by
  rw [downward,Option.isSome_map,complete cover]
  constructor
  · rintro ⟨a,m⟩
    exact ⟨_,(S.dual_iff a).mp m⟩
  · rintro ⟨a,m⟩
    exact ⟨a.flip, (S.dual_iff _).mpr (by simpa)⟩

theorem greatest (d : S.dual.Deterministic) (ok : S.downward xs = some b)
    (model : S.Models c) : c.Below b := by
  obtain ⟨f,yes,rfl⟩ := Option.map_eq_some.mp (show Bits.flip <$> S.dual.solve xs = some b from ok)
  have m : S.dual.Models c.flip := (S.dual_iff _).mpr (by simpa)
  simpa only [Bits.flip_flip] using (least d yes m).flip

end InvarGenT.Lattice.Multi.System
