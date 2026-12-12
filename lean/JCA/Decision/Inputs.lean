import JCA.Decision.Resolve

namespace JCA.Decision.Active
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
  (U : Fin n → Prop) [DecidablePred U] (D C : Constraint rank (Fin n))

def inputTest : Bool := (variables D).all fun i => decide (Source U i)

theorem input_test : inputTest U D = true ↔ InputOnly (Source U) D := by
  rw [inputTest,List.all_eq_true]
  constructor
  · exact fun h e m x occ => of_decide_eq_true (h x (covered D e m x occ))
  · intro h i mem
    obtain ⟨e,m,x⟩ := List.mem_flatMap.mp mem
    exact decide_eq_true (h e m i (by simpa using x))

variable [DecidableEq S]

instance uniformDecision (μ ν : Bodies rank n) (i : Fin n) :
    Decidable (Uniform U μ ν i) :=
  decidable_of_iff (∀ x ∈ (ν i).vars, ∀ y ∈ (ν i).vars,
    (request U μ ν x).isSome = (request U μ ν y).isSome) (by simp [Uniform])

instance finalDecision (i : Fin n) : Decidable (Final U i) := by
  unfold Final
  infer_instance

instance simpleDecision (μ ν : Bodies rank n) : Decidable (Simple U μ ν) := by
  unfold Simple
  infer_instance

variable (base : Tree rank)

/-- Try the canonical solution first. In the simple cases failure
    already decides the problem. Elsewhere try the finite list of
    constraints recording which whole generators were used. -/
def solve : Option (Bodies rank n) :=
  (unify D).bind fun μ => (unify (D ++ C)).bind fun ν =>
    match attempt U base μ ν with
    | some B => some B
    | none => if Simple U μ ν then none else guess U base D C μ ν

theorem solve_sound (inside : InputOnly (Source U) D)
    {B} (yes : solve U D C base = some B) : ∃ η, Good U D C B η := by
  obtain ⟨μ,p,h⟩ := Option.bind_eq_some.mp yes
  obtain ⟨ν,j,ok⟩ := Option.bind_eq_some.mp h
  cases e : attempt U base μ ν with
  | some T =>
    rw [e] at ok
    cases ok
    exact (attempt_ok (unify_mgu j) e).good base inside (unify_mgu p)
  | none =>
    rw [e] at ok
    change (if Simple U μ ν then none else guess U base D C μ ν) = some B at ok
    split at ok
    · contradiction
    · exact guess_sound base inside (unify_mgu p) ok

/-- The entire input-and-data fragment needs no enumeration of the
    signature, even with interleaved outputs under branching symbols. -/
theorem solve_iff (A : Alphabet rank) (inside : InputOnly (Source U) D) :
    (solve U D C base).isSome = true ↔
      HasPrefixAnswer U (fun _ : Unit => D) (fun _ => C) := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨B,yes⟩
    exact (good_iff A _ _ _).mpr ⟨B,solve_sound U D C base inside yes⟩
  · intro answer
    obtain ⟨μ,ν,p,j,_,_,f⟩ := necessary_unifications A inside answer
    rw [solve,p,j,Option.some_bind,Option.some_bind]
    cases e : attempt U base μ ν with
    | some => exact ⟨_,rfl⟩
    | none =>
      have failed : ¬ Simple U μ ν := by
        intro simple
        obtain ⟨T,h⟩ := attempt_complete base inside (unify_mgu p) (unify_mgu j) simple f
        rw [e] at h
        contradiction
      simp only [if_neg failed]
      exact guess_complete base inside (unify_mgu p) (unify_mgu j) f

end JCA.Decision.Active

namespace JCA.Decision
open Certificate

variable {S : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]
  (U : Fin n → Prop) [DecidablePred U] (letters : List S)
  (base : Tree rank) (D C : Constraint rank (Fin n))

/-- Prefer generator search when the premise contains only inputs
    and initial data. Otherwise use the general certificate bound. -/
def run : Option (Constraint rank (Fin n ⊕ Empty)) :=
  if Active.inputTest U D then (Active.solve U D C base).map (emit U)
  else synthesize U letters D C

theorem run_sound (all : ∀ s, s ∈ letters) (A : Alphabet rank)
    {E} (h : run U letters base D C = some E) :
    Valid U E ∧ Answers (fun _ : Unit => D) (fun _ => C) (projects E) := by
  unfold run at h
  split at h
  · rename_i test
    obtain ⟨B,yes,rfl⟩ := Option.map_eq_some'.mp h
    obtain ⟨η,good⟩ := Active.solve_sound U D C base ((Active.input_test ..).mp test) yes
    refine ⟨emits_valid U good.scope,?_⟩
    rw [(emits_exact U good.scope).eq]
    exact fun _ => (checks_iff A D C B).mp
      ((check_iff A).mp ⟨⟨η,good.active⟩,good.relevance⟩)
  · exact synthesis_sound U letters D C all A h

theorem run_iff (all : ∀ s, s ∈ letters) (A : Alphabet rank) :
    (run U letters base D C).isSome = true ↔
      HasPrefixAnswer U (fun _ : Unit => D) (fun _ => C) := by
  unfold run
  split
  · rename_i test
    rw [Option.isSome_map']
    exact Active.solve_iff U D C base A ((Active.input_test ..).mp test)
  · exact synthesis_complete U letters D C all A

end JCA.Decision
