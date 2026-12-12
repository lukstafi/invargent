import JCA.Unary.Translate

namespace JCA.Unary
open InvarGenT InvarGenT.Indexed InvarGenT.Linear

variable {A X : Type} [DecidableEq X]

def solveLengths (s : System A X) : Option (X → Nat) :=
  (Presburger.search (.model (formula s))).join.map (read (support s))

theorem length_sound {s : System A X} {l : X → Nat}
    (ok : solveLengths s = some l) : Balanced s l := by
  unfold solveLengths at ok
  cases h : Presburger.search (.model (formula s)) with
  | none => simp [h] at ok
  | some ans =>
    cases ans with
    | none => simp [h] at ok
    | some ρ =>
      simp [h] at ok
      subst l
      exact decode_model (Presburger.search_matches h)

theorem solveLengths_iff (s : System A X) :
    (solveLengths s).isSome ↔ ∃ l, Balanced s l := by
  have ready : Presburger.supported (Presburger.body (.model (formula s))) := fragment s
  rw [← model_iff,show (∃ ρ, valid ρ (formula s)) ↔
      (Symbolic.Request.model (L := integers.language) (formula s)).Sat from
        (Presburger.sat_iff (.model (formula s))).symm,
    ← (Presburger.correct ready).1]
  unfold solveLengths Presburger.solve
  cases Presburger.search (.model (formula s)) with
  | none => simp
  | some answer => cases answer <;> simp

/-- Lengths give a decision procedure for one-letter alphabets.
    If the input contains no letters, assign the empty word everywhere. -/
def solve (s : System A X) : Option (X → List A) :=
  match first s with
  | none => some fun _ => []
  | some a => (solveLengths s).map (words a)

variable [Subsingleton A]

theorem sound {s : System A X} {σ : X → List A}
    (ok : solve s = some σ) : Solves s σ := by
  unfold solve at ok
  split at ok
  · rename_i h
    cases ok
    exact no_literals h
  · rename_i a _
    obtain ⟨l,yes,rfl⟩ := Option.map_eq_some.mp ok
    exact (words_iff a s l).mpr (length_sound yes)

theorem solve_iff (s : System A X) : (solve s).isSome ↔ Sat s := by
  constructor
  · intro ok
    obtain ⟨σ,e⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨σ,sound e⟩
  · intro yes
    unfold solve
    split
    · rfl
    · rename_i a _
      change (words a <$> solveLengths s).isSome = true
      rw [Option.isSome_map,solveLengths_iff]
      exact (sat_lengths_iff a s).mp yes

theorem none_iff (s : System A X) : solve s = none ↔ ¬ Sat s := by
  rw [← solve_iff]
  cases solve s <;> simp

/-- Open JCA.Unary to use the solver through Lean's decidability interface. -/
scoped instance decideSat (s : System A X) : Decidable (Sat s) :=
  decidable_of_iff (solve s).isSome (solve_iff s)

end JCA.Unary
