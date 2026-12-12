import JCA.Chains.Isolation

namespace JCA.Chains.System
variable {I C X : Type} [DecidableEq I] [DecidableEq C]
    (R : System I C X) (first : I)

/-- Read a candidate solution in the reference colour. -/
def extract (d : I × X → Closed I C) (x : X) := erase R.base (d (first,x))

omit [DecidableEq I] [DecidableEq C] in
@[simp] theorem extract_copies (d : X → Data C) : R.extract first (copies d) = d := by
  funext x; simp [extract,copies]

/-- The colour and synchronization goals already force a single
    substitution, independently of the test goal. -/
theorem synchronize_copies {d : I × X → Closed I C}
    (colour : ∀ p : I × X, R.Conv first .colour (d p) (atom p.1 R.base))
    (sync : ∀ p : I × X, R.Conv first .synchronize (d p) (d (first,p.2))) :
    copies (R.extract first d) = d := by
  funext p
  have pure := (colour_iff p.1).mp (colour p)
  unfold copies extract
  rw [← sync_erase (sync p)]
  exact recover R.base pure

theorem reverse {d : I × X → Closed I C} (sol : (R.target first).Solves d) :
    R.Solves (R.extract first d) ∧ copies (R.extract first d) = d := by
  have c := (R.components_iff first d).mp sol
  have eq := R.synchronize_copies first c.colour c.sync
  refine ⟨?_,eq⟩
  intro i
  have h := c.test i
  rw [← eq,sub_paint,sub_paint] at h
  exact (test_iff i _ _).mp h

/-- Every solution of the three-goal system is exactly the family
    of copies of one original solution. -/
theorem solutions (d : I × X → Closed I C) :
    (R.target first).Solves d ↔ ∃ e, R.Solves e ∧ copies e = d := by
  constructor
  · intro sol
    exact ⟨_,R.reverse first sol⟩
  · rintro ⟨e,h,rfl⟩
    exact R.forward first h

/-- FSCD lem:chains, the equivalence of solvability. -/
theorem chains :
    (∃ d, (R.target first).Solves d) ↔ ∃ e, R.Solves e := by
  constructor
  · rintro ⟨_,sol⟩
    exact ⟨_,(R.reverse first sol).1⟩
  · rintro ⟨_,sol⟩
    exact ⟨_,R.forward first sol⟩

/-- Compose the two reductions. The right side ranges over the
    original signature. The left side asks for a finite conjunction
    of equations over just one binary symbol and one constant. -/
theorem binary :
    HasAnswer (R.index first).D (R.index first).C ↔ ∃ d, R.Solves d :=
  ((R.index first).reduction (atom first R.base)).trans (R.chains first)

/-- Every finite source, including the empty system. -/
def compile := R.augment.index none

theorem reduction : HasAnswer R.compile.D R.compile.C ↔ ∃ d, R.Solves d := by
  rw [compile, R.augment.binary none]
  exact exists_congr R.augment_iff

theorem shape (row : Bool) :
    (R.compile.D row).length = 1 ∧ (R.compile.C row).length = 1 :=
  R.compile.one_equation row

end JCA.Chains.System
