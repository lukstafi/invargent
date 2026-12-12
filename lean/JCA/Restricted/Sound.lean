import JCA.Restricted.Wide

namespace JCA.Restricted.Wide
open Binary Binary.Problem Binary.Signature Pattern Branching Programs Grid

variable {G I H X : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq H] [DecidableEq I] (E : R.Index) (l : I → Source L H)
    (A : Template H I) (t : Raw)

local notation "P" => program E A t
local notation "B" => Grid.pad P
local notation "F" => Padding.pad B
local notation "D" => Spare.D B (Spare.index E) l
local notation "C" => Spare.C B (Spare.index E) l

theorem live (Q : (Spare.add R).Var → (P).Term X) (i : Bool) :
    (∃ g, inst Q g ∧ inst (intro P i) g) ↔ ∃ g, inst Q g ∧ Holds (D i) g := by
  simp only [guard,inst]
  exact exists_congr fun g => and_congr_right fun _ => exists_congr fun b =>
    ⟨fun eq => (funext eq).symm,fun eq => congrFun eq.symm⟩

include l in
theorem forced {Q : (Spare.add R).Var → (P).Term X} (ok : Accept P Q)
    (θ : X → (P).Ty) : (Q (Spare.atSpare R)).eval θ = full P := by
  have sat (i : Bool) : ∃ ρ, Holds (D i) (fun v => (Q v).eval ρ) := by
    obtain ⟨g,⟨ρ,e⟩,pre⟩ := (live E l A t Q i).mp (ok i).1
    exact ⟨ρ,by rwa [funext e] at pre⟩
  have opened (i : Bool) : ∃ c : (H ⊕ I) ⊕ V t → (P).Ty,
      (Q (Spare.atSpare R)).eval θ = ((P).extend.term (box t _ i)).eval c := by
    obtain ⟨ρ,h,same⟩ := Spare.recheck_fixed B (Spare.index E) l rfl sat θ i
    obtain ⟨b,e⟩ := (guard E l A t _ _).mp h
    obtain ⟨c,eq⟩ := (ok i).2 _ ⟨ρ,fun _ => rfl⟩ b e.symm
    rw [← same,← congrFun e (Spare.atSpare R)]
    exact ⟨c,eq (.inl none)⟩
  obtain ⟨c,h⟩ := opened false
  obtain ⟨d,k⟩ := opened true
  exact h.trans (collision P c d (h.symm.trans k))

theorem body (fits : Fits R l A t) (i : Bool) (b : Coord (Option H) I → (P).Ty)
    (fixed : b (.inl none) = full P) :
    inst (use P i) b ↔ Holds (C i) ((P).introIndices i b) := by
  rw [Spare.C,Padding.rows,Fixed.use _ _ _ (B).pad_keeps]
  constructor
  · rintro ⟨θ,eq⟩
    have got : ∀ v, θ (.inr v) = solution F v :=
      Grid.unique P i θ ((eq (.inl none)).symm.trans fixed)
    let c : Option H ⊕ I → (P).Ty
      | .inl none => b (.inl none)
      | .inl (some x) => θ (.inl (.inl x))
      | .inr j => θ (.inl (.inr j))
    have same : ∀ x, θ (.inl x) = c (shift x) := by rintro (_|_) <;> rfl
    have old (y : Coord H I) :
        ((F).term (Fixed.U (Spare.add R) (Spare.goals l) i (raiseCoord y))).eval c =
        b (raiseCoord y) :=
      (on_old E l A t fits i y θ c same (got _)).symm.trans (eq _).symm
    refine ⟨c,?_⟩
    funext y
    rcases y with ((_ | x) | p)
    · rfl
    · exact old (.inl x)
    · exact old (.inr p)
  · rintro ⟨c,h⟩
    let θ := Sum.elim (fun x => c (shift x)) (solution (t := t) F)
    have old (y : Coord H I) : (P).useIndices i θ (raiseCoord y) = b (raiseCoord y) :=
      (on_old E l A t fits i y θ c (fun _ => rfl) rfl).trans (congrFun h _)
    refine ⟨θ,?_⟩
    rintro ((_ | x) | p)
    · exact fixed.trans (matched P i _).symm
    · exact (old (.inl x)).symm
    · exact (old (.inr p)).symm

theorem exact (fits : Fits R l A t) (Q : (Spare.add R).Var → (P).Term X) :
    Accept P Q ↔ Answers D C (inst Q) ∧ ∀ θ, (Q (Spare.atSpare R)).eval θ = full P := by
  constructor
  · intro ok
    have fixed := forced E l A t ok
    refine ⟨fun i => ⟨(live E l A t Q i).mp (ok i).1,?_⟩,fixed⟩
    rintro g ⟨θ,h⟩ pre
    obtain ⟨b,rfl⟩ := (guard E l A t _ _).mp pre
    exact (body E l A t fits i b ((h (Spare.atSpare R)).trans (fixed θ))).mp
      ((ok i).2 _ ⟨θ,h⟩ b rfl)
  · rintro ⟨ok,fixed⟩ i
    refine ⟨(live E l A t Q i).mpr (ok i).1,?_⟩
    rintro g ⟨θ,h⟩ b rfl
    exact (body E l A t fits i b ((h (Spare.atSpare R)).trans (fixed θ))).mpr
      ((ok i).2 _ ⟨θ,h⟩ ((guard E l A t _ _).mpr ⟨b,rfl⟩))

theorem reduction (fits : Fits R l A t) (base : Ground L)
    (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.Inhabits P Grid.alphabet Γ inv ↔ ∃ d, (Fixed.change R l).Solves d := by
  rw [← exists_iff]
  constructor
  · rintro ⟨_,Q,ok⟩
    exact Spare.get_fixed B (Spare.index E) l rfl base ((exact E l A t fits Q).mp ok).1
  · intro yes
    obtain ⟨X,Q,ok,fixed⟩ := Spare.set_fixed B (Spare.index E) l rfl (full P) base yes
    exact ⟨_,Q,(exact E l A t fits Q).mpr ⟨ok,fun θ => by rw [fixed,eval_lift]⟩⟩

end JCA.Restricted.Wide
