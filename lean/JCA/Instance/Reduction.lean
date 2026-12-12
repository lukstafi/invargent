import JCA.Instance.Symbolic
import JCA.Instance.Plan
import JCA.Construction

namespace JCA.Binary.Problem.Index

variable {G I H X : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
  (E : R.Index) (D : R.Plan)

def equations (row : Bool) : Row R.Var where
  premise := E.slots.items.map (D.premiseEq row)
  conclusion := E.goals.items.map (R.conclusionEq row)

theorem equations_single (row : Bool) : (E.equations D row).Single := by
  constructor
  · intro e mem
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
    exact D.premiseEq_one row s
  · intro e mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact conclusionEq_one row i

private theorem wrote_all {A V : Type} (xs : Cover A) (f : A → Eqn V) (θ : V → Raw) :
    Satisfies (xs.items.map f) θ ↔ ∀ a, (f a).1.sub θ = (f a).2.sub θ := by
  constructor
  · exact fun h a => h _ (List.mem_map.mpr ⟨a,xs.complete _,rfl⟩)
  · intro h e mem
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact h a

theorem premise_iff (row : Bool) (θ : R.Var → Raw) :
    Satisfies (E.equations D row).premise θ ↔ D.premise row (tupleOf θ) := by
  rw [equations, wrote_all]
  simp only [Plan.premiseEq, Plan.openValue_sub, symbolic_sub]
  rfl

theorem conclusion_iff (row : Bool) (θ : R.Var → Raw) :
    Satisfies (E.equations D row).conclusion θ ↔ conclusion row (tupleOf θ) := by
  rw [equations, wrote_all]
  unfold conclusion
  apply forall_congr'
  intro i
  simp only [conclusionEq]
  split
  · rw [cell_sub, encode_sub]; rfl
  · rfl

theorem answer_iff (p : R.Tuple X) :
    PatternAnswer (E.equations D) p.flat ↔ Answer D p := by
  constructor
  · intro ok
    refine ⟨p.single_iff.mp ok.single, ?_, ?_⟩
    · intro b
      obtain ⟨θ,h,w⟩ := ok.witness b
      exact ⟨θ,h,(E.premise_iff D b _).mp w⟩
    · intro b θ h pre
      exact (E.conclusion_iff D b (read p.flat θ)).mp
        (ok.relevant b θ h ((E.premise_iff D b _).mpr pre))
  · intro ok
    refine ⟨p.single_iff.mpr ok.single, ?_, ?_⟩
    · intro b
      obtain ⟨θ,h,w⟩ := ok.witness b
      exact ⟨θ,h,(E.premise_iff D b _).mpr w⟩
    · intro b θ h pre
      exact (E.conclusion_iff D b _).mpr (ok.relevant b θ h ((E.premise_iff D b _).mp pre))

theorem equations_iff (base : Ground L) :
    (∃ (X : Type) (p : R.Var → Bin X), PatternAnswer (E.equations D) p) ↔
      ∃ env, R.Solves env := by
  rw [← binary_iff D base]
  constructor
  · rintro ⟨X,p,h⟩
    exact ⟨X,tupleOf p,(E.answer_iff D _).mp (by simpa using h)⟩
  · rintro ⟨X,p,h⟩
    exact ⟨X,p.flat,(E.answer_iff D _).mpr h⟩

variable [DecidableEq I]

/-- The final reduction writes two rows of one implication each. Each
    premise and conclusion consists of one equation. -/
def reduce (row : Bool) : Row R.Var := (E.equations E.plan row).packed

theorem reduce_single (row : Bool) : (E.reduce row).Single :=
  (E.equations_single E.plan row).packed

theorem reduce_lengths (row : Bool) :
    (E.reduce row).premise.length = 1 ∧ (E.reduce row).conclusion.length = 1 := ⟨rfl,rfl⟩

theorem reduce_iff (base : Ground L) :
    (∃ (X : Type) (p : R.Var → Bin X), PatternAnswer E.reduce p) ↔
      ∃ env, R.Solves env := by
  rw [← E.equations_iff E.plan base]
  exact exists_congr fun X => exists_congr fun p => packed_iff (E.equations E.plan) p

end JCA.Binary.Problem.Index
