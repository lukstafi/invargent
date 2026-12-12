import JCA.Decision.One

namespace JCA.Decision
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
  (U : Fin n → Prop) [DecidablePred U]

def play (B : Bodies rank n) (g : Inputs rank n) : Inputs rank n :=
  fun i => (B i).eval g

omit [DecidablePred U] in
theorem legal {B : Bodies rank n} (ok : Strategy U B) : Legal U (play B) := by
  constructor
  · intro g i hi
    simp [play,ok.1 i hi,eval]
  · intro g t i hi agree
    apply congr_eval
    intro x h
    obtain ⟨univ,lt⟩ := ok.2 i hi _ h
    exact agree x univ lt

theorem replay {B : Bodies rank n} (ok : Strategy U B) (g : Inputs rank n) :
    play B (play B g) = play B g := by
  funext i
  by_cases h : U i
  · exact (legal U ok).1 _ _ h
  · exact (legal U ok).2 _ _ i h (fun j hj _ => (legal U ok).1 _ j hj)

/-- Emit just the output equations. These need no auxiliary names. -/
def emit (B : Bodies rank n) : Constraint rank (Fin n ⊕ Empty) :=
  equations ((names n).filter fun i => decide (¬ U i))
    (fun i => (B i).sub (fun x => hole (.inl x)))

theorem emitted {B : Bodies rank n} (ok : Strategy U B) (g : Inputs rank n)
    (b : Empty → Tree rank) :
    Holds (emit U B) (Sum.elim g b) ↔ g = play B g := by
  simp only [Holds,emit,equations,List.forall_mem_map,List.mem_filter,mem_names,true_and,
    decide_eq_true_eq,eval_sub,eval,Sum.elim_inl]
  constructor
  · intro h
    funext i
    by_cases hi : U i
    · exact ((legal U ok).1 _ i hi).symm
    · exact h i hi
  · exact fun eq i _ => congrFun eq i

theorem emits_valid {B : Bodies rank n} (ok : Strategy U B) : Valid U (emit U B) :=
  fun b => ⟨play B,legal U ok,fun g => (emitted U ok _ b).mpr (replay U ok g).symm⟩

theorem emits_exact {B : Bodies rank n} (ok : Strategy U B) : Presents (emit U B) B := by
  intro g
  constructor
  · rintro ⟨b,h⟩
    exact ⟨g,congrFun ((emitted U ok _ b).mp h)⟩
  · rintro ⟨t,eq⟩
    refine ⟨Empty.elim,(emitted U ok _ _).mpr ?_⟩
    rw [show g = play B t from funext eq]
    exact (replay U ok t).symm

variable [DecidableEq S] (letters : List S) (D C : Constraint rank (Fin n))

def synthesize : Option (Constraint rank (Fin n ⊕ Empty)) :=
  (one U letters D C).map (fun result => emit U result.2)

theorem synthesis_sound (all : ∀ s, s ∈ letters) (A : Alphabet rank)
    {E : Constraint rank (Fin n ⊕ Empty)} (h : synthesize U letters D C = some E) :
    Valid U E ∧ Answers (fun _ : Unit => D) (fun _ => C) (projects E) := by
  obtain ⟨⟨_,B⟩,yes,rfl⟩ := Option.map_eq_some'.mp h
  obtain ⟨ok,check,_⟩ := one_height U letters D C all A yes
  refine ⟨emits_valid U ok,?_⟩
  rw [(emits_exact U ok).eq]
  exact fun _ => (checks_iff A D C B).mp check

theorem synthesis_complete (all : ∀ s, s ∈ letters) (A : Alphabet rank) :
    (synthesize U letters D C).isSome = true ↔
      HasPrefixAnswer U (fun _ : Unit => D) (fun _ => C) := by
  simp only [synthesize,Option.isSome_map']
  exact one_iff U letters D C all A

end JCA.Decision
