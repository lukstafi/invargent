import JCA.Repeated.Slots

namespace JCA.Repeated.Fixed
open Binary Binary.Problem

variable {G H I X : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
  (s : I → Source L H) (D : R.Plan) (E : R.Index)

def equality (R : Problem L H) (b : Bool) (i : I) : Binary.Eqn R.Var :=
  let A := R.symbolic
  (A.proofAt i true,if R.group i = b then cell L i (encode L A.inputs (s i)) (A.proofAt i false)
    else A.proofAt i false)

/-- Write new conclusions on the original public variable names. -/
def raw (b : Bool) : Row R.Var where
  premise := (E.equations D b).premise
  conclusion := E.goals.items.map (equality s R b)

theorem single (b : Bool) : (raw s D E b).Single := by
  refine ⟨(E.equations_single D b).1,?_⟩
  intro e mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  refine ⟨trivial,?_⟩
  simp only [equality]
  split
  · exact (one_cell ..).mpr ⟨one_encode (d := R.symbolic.inputs) (fun _ => trivial) _, trivial⟩
  · trivial

theorem same_conclusion (b : Bool) (θ : R.Var → Raw) :
    Satisfies (raw s D E b).conclusion θ ↔
    Satisfies ((index s E).equations (plan s D) b).conclusion (θ ∘ rename s) := by
  rw [Index.conclusion_iff]
  simp only [Satisfies,raw,List.forall_mem_map,E.goals.complete,forall_const,conclusion]
  apply forall_congr'
  intro i
  simp only [equality,changeLhs]
  split
  · rw [cell_sub,encode_sub]; rfl
  · rfl

theorem same_answer (p : R.Var → Bin X) :
    PatternAnswer (raw s D E) p ↔
    PatternAnswer ((index s E).equations (plan s D)) (p ∘ rename s) := by
  constructor
  · intro ok
    refine ⟨fun _ => ok.single _,?_,?_⟩
    · intro b
      obtain ⟨θ,h,w⟩ := ok.witness b
      exact ⟨θ,h,(same_premise s D E b _).mp w⟩
    · intro b θ h pre
      exact (same_conclusion s D E b (read p θ)).mp
        (ok.relevant b θ h ((same_premise s D E b _).mpr pre))
  · intro ok
    refine ⟨?_,?_,?_⟩
    · intro v
      simpa only [Function.comp_apply,rename_inverse] using ok.single (inverse s v)
    · intro b
      obtain ⟨θ,h,w⟩ := ok.witness b
      exact ⟨θ,h,(same_premise s D E b _).mpr w⟩
    · intro b θ h pre
      exact (same_conclusion s D E b (read p θ)).mpr
        (ok.relevant b θ h ((same_premise s D E b _).mp pre))

theorem patterns (base : Ground L) :
    (∃ (X : Type) (p : R.Var → Bin X), PatternAnswer (raw s D E) p) ↔
    ∃ d, (changeLhs R s).Solves d := by
  rw [← (index s E).equations_iff (plan s D) base]
  constructor
  · rintro ⟨X,p,ok⟩
    exact ⟨_,_,(same_answer s D E p).mp ok⟩
  · rintro ⟨X,p,ok⟩
    refine ⟨X,p ∘ inverse s,(same_answer s D E _).mpr ?_⟩
    simpa only [Function.comp_def,inverse_rename] using ok

variable [DecidableEq I]

def result (b : Bool) := Signature.translate (raw s E.plan E b).packed.conclusion

theorem fixed_result {b : Bool} (agree : ∀ i, R.group i = b → s i = R.lhs i) :
    result s E b = E.C b := by
  have same : equality s R b = R.conclusionEq b := by
    funext i
    unfold equality conclusionEq
    by_cases h : R.group i = b
    · rw [agree i h]
    · simp only [if_neg h]
  simp only [result,Index.C,Index.reduce,raw,Row.packed,Index.equations,same]

theorem reduction (base : Ground L) :
    HasAnswer E.D (result s E) ↔ ∃ d, (changeLhs R s).Solves d := by
  refine (Signature.answer_iff (rows := fun b => (raw s E.plan E b).packed) E.variables
    (fun b => (single s E.plan E b).packed)).trans ?_
  rw [← patterns s E.plan E base]
  exact exists_congr fun X => exists_congr fun p => packed_iff (raw s E.plan E) p

end JCA.Repeated.Fixed
