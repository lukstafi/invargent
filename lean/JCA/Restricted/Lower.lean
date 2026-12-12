import JCA.Restricted.Erase

namespace JCA.Restricted.Tagged
open Binary Binary.Problem Binary.Signature Pattern Branching Programs

variable {G I H X : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq H] [DecidableEq I] {E : R.Index} (l : I → Source L H)
    {A : Wide.Template H I} {t : Raw}

local notation "P" => program E A t
local notation "B" => Tagged.pad P
local notation "F" => Padding.pad B
local notation "D" => Padding.rows B E.D
local notation "CC" => Padding.rows B (Fixed.C E l)

theorem before_eq (fits : Wide.Fits R l A t) (i : Bool) (y : Coord H I)
    (c : Param H I t → (P).Ty)
    (solved : (fun v => c (.inr v)) = Grid.solution (t := t) F) :
    (P).useIndices i c (.inl y) =
      ((F).term (Fixed.U R l i y)).eval (fun x => c (.inl x)) := by
  change ((P).extend.term ((old t).term ((A i y).sub _))).eval c = _
  rw [old_eq,← fits,← Frames.sub_term,← Frames.sub_term,eval_sub,eval_sub]
  apply congr_eval
  rintro (_|x) _
  · exact (congrFun solved (Grid.root t)).trans (Wide.constant _ _ _).symm
  · rfl


variable {Q : Public R t → (program E A t).Term X} (ok : Accept (program E A t) Q)
namespace Live

include ok

theorem consequence (fits : Wide.Fits R l A t) (i : Bool) (θ : X → (P).Ty)
    (pre : Pre E A t i (fun v => (Q v).eval θ)) :
    Holds (CC i) (fun v => (Q (.inl v)).eval θ) := by
  obtain ⟨c,h⟩ := ((translated _ _ _ Q).mp ok i).2 θ pre
  have sol := solved ok i θ pre c (fun v => h (.inr (v,true))) (fun v => h (.inr (v,false)))
  rw [Padding.rows,Fixed.use _ _ _ (B).pad_keeps]
  exact ⟨fun x => c (.inl x),funext fun y =>
    (before_eq l fits i y c sol).symm.trans (h (.inl y)).symm⟩

/-- Fix the names of all new slots to a. The remaining old slots
    are still parameters. -/
noncomputable def freeze (x : X) : Term X := by
  classical
  exact if ∃ v, name ok v = x then leaf else hole x

noncomputable def down (v : R.Var) := ((erase P).term (Q (.inl v))).sub (freeze ok)

theorem cleared (i : Bool) (θ : X → (P).Ty) (pre : Pre E A t i (fun v => (Q v).eval θ)) :
    inst (down ok) (fun v => (erase P).tree ((Q (.inl v)).eval θ)) := by
  let ρ x := (erase P).tree (θ x)
  have same : (fun x => (freeze ok x).eval ρ) = ρ := by
    funext x
    rw [freeze]
    split
    · rename_i yes
      obtain ⟨v,rfl⟩ := yes
      have h := pre.2 v
      simp only [aux ok,eval] at h
      unfold ρ
      rw [h,drop_key]
      rw [leaf,eval,atom]
      congr 1; funext j; exact nomatch j
    · rfl
  refine ⟨ρ,fun v => ?_⟩
  rw [down,eval_sub,same]
  exact ((erase P).eval_term _ θ).symm

theorem replay_old (i : Bool) (θ : X → T)
    (pre : Holds (E.D i) (fun v => (down ok v).eval θ)) :
    ∃ ρ, Pre E A t i (fun v => (Q v).eval ρ) ∧
      ∀ v, (erase P).tree ((Q (.inl v)).eval ρ) = (down ok v).eval θ := by
  obtain ⟨ω,openCase⟩ := witness ok i
  let d := defs ok i
  let η x := (freeze ok x).eval θ
  have sat := (equation ok i ω).mpr openCase
  have solved : d.Projected (erase P) η := by
    rw [source_premise] at pre
    have fromOld (s : R.Slot) :
        ((erase P).term (Q (.inl (.inr s)))).eval η =
          (Branching.rhs E.plan i s).eval (fun v => ((erase P).term (Q (.inl v))).eval η) := by
      simpa only [down,eval_sub,η] using pre s
    rintro (s|v)
    · have h := fromOld s
      have slotEq : Q (.inl (.inr s)) = hole ((before ok).name s) := (before ok).slot s
      rw [slotEq] at h
      change η ((before ok).name s) = ((erase P).term
        (((F).term (Branching.rhs E.plan i s)).sub (prev E A t Q))).eval η
      rw [← Frames.sub_term,original,eval_sub]
      exact h
    · change η (name ok v) = ((erase P).term (mark P i v (Q (value v)))).eval η
      rw [drop_mark]
      unfold η
      rw [freeze,if_pos (show ∃ u, name ok u = name ok v from ⟨v,rfl⟩),leaf,eval,atom]
      congr 1; funext j; exact nomatch j
  obtain ⟨ρ,run,same⟩ := d.lift (erase P) sat solved (init := fun x => (F).tree (η x))
    (fun _ => image P _)
  refine ⟨ρ,(equation ok i ρ).mp run,fun v => ?_⟩
  rw [← (erase P).eval_term,funext same,down,eval_sub]

theorem reflect (fits : Wide.Fits R l A t) :
    Answers E.D (Fixed.C E l) (inst (down ok)) := by
  intro i
  constructor
  · obtain ⟨θ,pre⟩ := witness ok i
    exact ⟨_,cleared ok i θ pre,projected P (C := E.D i) pre.1⟩
  · rintro g ⟨θ,h⟩ pre
    rw [funext h] at pre ⊢
    obtain ⟨ρ,r,same⟩ := replay_old ok i θ pre
    rw [← funext same]
    exact projected P (C := Fixed.C E l i) (consequence l ok fits i ρ r)

end Live
end JCA.Restricted.Tagged
