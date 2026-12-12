import JCA.Restricted.Tagged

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

def Pre (i : Bool) (g : (P).Indices) :=
  Holds (D i) (fun v => g (.inl v)) ∧ ∀ v, g (slot v) = key P i (g (value v)) (g (value v))

theorem unchanged (i : Bool) (g : R.Var → (P).Ty) :
    Holds ((B).rows (Fixed.D E l) i) g ↔ Holds (D i) g := by
  rw [Padding.rows,Fixed.D,Fixed.holds_relabel]
  have same : (fun v => g (Fixed.toOld l v)) = g ∘ Fixed.toOld l := rfl
  rw [same]
  rw [unpack_premise _ _ (B).pad_keeps,Padding.rows,unpack_premise _ _ (B).pad_keeps]
  have eq (s : (Fixed.change R l).Slot) :
      ((F).term (Branching.rhs (Fixed.index E l).plan i s)).eval (g ∘ Fixed.toOld l) =
        ((F).term (Branching.rhs E.plan i (Fixed.backSlot l s))).eval g := by
    unfold Branching.rhs
    rw [← Fixed.subst_open,← Fixed.subst_open,Fixed.unchanged]
    simp only [Fixed.sub_embed,← Frames.sub_term,eval_sub]
    rfl
  simp only [eq]
  simp only [Function.comp_apply,Fixed.toOld,Sum.map_inr]
  constructor
  · intro h s
    simpa only [Fixed.back_new] using h (Fixed.newSlot l s)
  · exact fun h s => h _

theorem guard (i : Bool) (g : (P).Indices) :
    Pre E A t i g ↔ ∃ b, (P).introIndices i b = g := by
  rw [Pre,← unchanged E R.lhs A t,Padding.rows,Fixed.guard _ _ _ (B).pad_keeps]
  have eq (b : Field H I t → (P).Ty) (v : R.Var) :
      (P).introIndices i b (.inl v) = ((F).term (Fixed.K E i v)).eval (fun y => b (.inl y)) := by
    change ((P).extend.term ((old.term (Fixed.K E i v)).sub _)).eval b = _
    rw [← Frames.sub_term,eval_sub,old_eq]
    rfl
  have tagged (b : Field H I t → (P).Ty) (v : Grid.V t) :
      (P).introIndices i b (slot v) = key P i (b (.inr (v,false))) (b (.inr (v,false))) :=
    tag_eval P i _ _ _
  constructor
  · rintro ⟨⟨b,h⟩,k⟩
    refine ⟨Sum.elim b (fun p => g (.inr (.inl p))),?_⟩
    funext v
    rcases v with v | (p|v)
    · rw [eq]; exact congrFun h v
    · rfl
    · exact (tagged _ v).trans (k v).symm
  · rintro ⟨b,rfl⟩
    exact ⟨⟨fun y => b (.inl y),funext fun v => (eq _ _).symm⟩,tagged b⟩

def Post (i : Bool) (g : (P).Indices) :=
  ∃ c : Param H I t → (P).Ty,
    ∀ y, g (Sum.elim (fun x => .inl (.inl x)) (fun v => .inr (.inl v)) y) =
      (P).useIndices i c y

theorem translated (Q : Public R t → (P).Term X) :
    Accept P Q ↔ ∀ i,
      (∃ θ, Pre E A t i (fun v => (Q v).eval θ)) ∧
      (∀ θ, Pre E A t i (fun v => (Q v).eval θ) → Post E A t i (fun v => (Q v).eval θ)) := by
  constructor
  · intro ok i
    constructor
    · obtain ⟨_,⟨θ,h⟩,b,e⟩ := (ok i).1
      exact ⟨θ,(guard E A t _ _).mpr ⟨b,(funext e).symm.trans (funext h)⟩⟩
    · intro θ pre
      obtain ⟨b,e⟩ := (guard E A t _ _).mp pre
      obtain ⟨c,k⟩ := (ok i).2 _ ⟨θ,fun _ => rfl⟩ b e.symm
      refine ⟨c,?_⟩
      rw [← e]
      rintro (x|y)
      · exact k (.inl x)
      · exact k (.inr y)
  · intro ok i
    constructor
    · obtain ⟨θ,h⟩ := (ok i).1
      obtain ⟨b,e⟩ := (guard E A t _ _).mp h
      exact ⟨_,⟨θ,fun _ => rfl⟩,b,congrFun e.symm⟩
    · rintro _ ⟨θ,e⟩ b rfl
      obtain ⟨c,k⟩ := (ok i).2 θ ((guard E A t _ _).mpr ⟨b,funext e⟩)
      rw [← funext e] at k
      refine ⟨c,?_⟩
      rintro (x|y)
      · exact k (.inl x)
      · exact k (.inr y)

end JCA.Restricted.Tagged
