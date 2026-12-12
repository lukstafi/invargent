import JCA.Restricted.Lower

namespace JCA.Restricted.Tagged
open Binary Binary.Problem Binary.Signature Pattern Branching Programs

variable {G I H X : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq H] [DecidableEq I] (E : R.Index) (l : I → Source L H)
    (A : Wide.Template H I) (t : Raw)

local notation "P" => program E A t
local notation "B" => Tagged.pad P
local notation "F" => Padding.pad B
local notation "D" => Padding.rows B E.D
local notation "C" => Padding.rows B (Fixed.C E l)

def expand (Q : R.Var → (P).Term X) : Public R t → (P).Term (X ⊕ Grid.V t)
  | .inl v => (Q v).sub fun x => hole (.inl x)
  | .inr (.inl (v,false)) => lift (Grid.solution F v)
  | .inr (.inl (v,true)) | .inr (.inr v) => hole (.inr v)

theorem expand_ok (fits : Wide.Fits R l A t) {Q : R.Var → (P).Term X}
    (ok : Answers D C (inst Q)) : Accept P (expand E A t Q) := by
  rw [translated]
  have orig (θ : X ⊕ Grid.V t → (P).Ty) (v : R.Var) :
      (expand E A t Q (.inl v)).eval θ = (Q v).eval (fun x => θ (.inl x)) := by
    rw [expand,eval_sub]; rfl
  intro i
  constructor
  · obtain ⟨g,⟨θ,h⟩,pre⟩ := (ok i).1
    refine ⟨Sum.elim θ (fun v => key P i (Grid.solution F v) (Grid.solution F v)),?_,?_⟩
    · simp only [orig,Sum.elim_inl,← h]; exact pre
    · intro v
      simp only [slot,value,expand,eval_lift]
      rfl
  · intro θ pre
    have h := pre.1
    simp only [orig] at h
    have post := (ok i).2 _ ⟨fun x => θ (.inl x),fun _ => rfl⟩ h
    rw [Padding.rows,Fixed.use _ _ _ (B).pad_keeps] at post
    obtain ⟨c,eq⟩ := post
    let ρ := Sum.elim c (Grid.solution (t := t) F)
    refine ⟨ρ,?_⟩
    rintro (y|⟨v,_|_⟩)
    · rw [before_eq l fits i y ρ rfl]
      exact (orig θ (.inl y)).trans (congrFun eq y).symm
    · exact eval_lift _ _
    · have test := pre.2 v
      simp only [slot,value,expand,eval_lift] at test
      rw [tested]
      have fixed : ((F).term (Grid.shape v)).eval (Grid.solution F) = Grid.solution F v :=
        Grid.eval_side F true (v,true)
      exact test.trans (congrArg (key P i (Grid.solution F v)) fixed.symm)

theorem reduction (fits : Wide.Fits R l A t) (base : Ground L)
    (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.Inhabits P alphabet Γ inv ↔ ∃ d, (Fixed.change R l).Solves d := by
  have old : HasAnswer ((B).rows (Fixed.D E l)) C ↔ HasAnswer D C := by
    simp only [HasAnswer,Answers,unchanged E l A t]
  rw [← exists_iff,← Fixed.reduction E l base,← (B).extension rfl,old]
  constructor
  · rintro ⟨_,Q,ok⟩
    obtain ⟨Y,Z,valid,separated⟩ := focus P ok
    have strong : Strong E A t Z := ⟨valid,separated⟩
    exact (B).forward ((answers_are_patterns false E.variables.complete _ _).mpr
      ⟨_,_,Live.reflect l strong fits⟩)
  · intro yes
    obtain ⟨X,Q,ok⟩ := (answers_are_patterns false E.variables.complete _ _).mp yes
    exact ⟨_,_,expand_ok E l A t fits ok⟩

end JCA.Restricted.Tagged
