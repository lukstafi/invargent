import InvarGenT.Multi.SparseCost
import InvarGenT.Multi.Independent
import InvarGenT.Multi.Certificate
import InvarGenT.Multi.Trim

namespace InvarGenT.Lattice.Multi.Task
variable {p : Order} (D : Task p)

/-- The scope-compatible pure bounds avoid enumerating rows for the
    construction. Separable comparisons can use the single-term algorithm. -/
def shortcut : Option (Terms p) :=
  if D.Pure .low then some (D.trimmed .low)
  else if D.Pure .high then some (D.trimmed .high)
  else if D.independent then some D.separate
  else none

theorem shortcut_exact {t : Terms p} (yes : D.shortcut = some t) (r : Reading) :
    D.Scoped t ∧ (D.Works r t ↔ D.Solvable r) := by
  rw [← D.validate_iff]
  rw [shortcut] at yes
  split at yes
  · rename_i h
    cases yes
    exact ⟨D.trimmed_scope h,D.trimmed_iff r h⟩
  split at yes
  · rename_i h
    cases yes
    exact ⟨D.trimmed_scope h,D.trimmed_iff r h⟩
  split at yes
  · rename_i h
    cases yes
    exact ⟨D.separate_scoped,separate_iff (D.independent_iff.mp h) _⟩
  · contradiction

/-- Check feasibility once using only the names in the premise.
    Each subsequent entailment is a propositional implication. -/
def verify (r : Reading) (t : Terms p) :=
  !D.initial r || !D.goals.any fun e => refute D.pre (D.instantiate t e)

theorem verify_iff (r : Reading) (t : Terms p) : D.verify r t ↔ D.Works r t := by
  have live := D.initial_iff r
  simp only [verify,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,live,
    List.any_eq_true,refute_iff]
  constructor
  · rintro (dead|no)
    · exact D.vacuous dead t
    by_cases ok : r.Live D.pre
    · apply (D.local_iff ok _).mp
      intro v pre e m
      apply (D.inst_iff ..).mp
      exact Classical.byContradiction fun bad => no ⟨e,m,v,pre,bad⟩
    · exact D.vacuous ok t
  · intro ok
    by_cases h : r.Live D.pre
    · right
      rintro ⟨e,m,v,pre,bad⟩
      exact bad ((D.inst_iff ..).mpr ((D.local_iff h t).mpr ok v pre e m))
    · exact .inl h

/-- A complete decision procedure for any number of simultaneous terms.
    Budget limits only the search for a small Horn plan. -/
def solve (r : Reading) (budget := 0) : Option (Terms p) :=
  match D.shortcut with
  | some t => if D.verify r t then some t else none
  | none =>
    if D.horn .high then D.projected r .high
    else if D.horn .low || budget == 0 then D.projected r .low
    else D.extract r budget .low

theorem solve_sound {r : Reading} {budget : Nat} {t : Terms p}
    (yes : D.solve r budget = some t) : D.Solution r t := by
  rw [solve] at yes
  split at yes
  · rename_i u win
    split at yes
    · rename_i ok
      cases yes
      exact ⟨(D.shortcut_exact win r).1,(D.verify_iff ..).mp ok⟩
    · contradiction
  · split at yes
    · exact D.projected_sound yes
    split at yes
    · exact D.projected_sound yes
    · exact D.extract_sound yes

theorem solve_iff (r : Reading) (budget : Nat) :
    (D.solve r budget).isSome ↔ D.Solvable r := by
  rw [solve]
  split
  · rename_i u win
    rw [← (D.shortcut_exact win r).2,← D.verify_iff]
    split <;> simp_all
  · split
    · exact D.projected_iff ..
    split
    · exact D.projected_iff ..
    · exact D.extract_iff ..

theorem solve_certified {r : Reading} {budget : Nat} {t : Terms p}
    (fresh : D.Fresh) (yes : D.solve r budget = some t) :
    D.certify t ∧ ∀ w ρ, D.request.Holds w ρ :=
  D.replay fresh (D.solve_sound yes)

end InvarGenT.Lattice.Multi.Task
