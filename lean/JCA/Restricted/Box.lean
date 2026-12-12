import JCA.Restricted.Grid

namespace JCA.Restricted.Grid
open Binary Binary.Signature Branching Pattern Programs

variable {X Y H : Type} {t : Raw}

/-- The only new old-signature symbol is a constructor with two
    arguments per node of the input. Its arity may grow with the input. -/
def rank (t : Raw) : Option Bool → Nat
  | some b => arity b
  | none => (vars t).both.items.length

def alphabet : Roster (Option Bool) :=
  ⟨[some false,some true,none],by rintro (_|(_|_)) <;> simp,by simp⟩

def old (t : Raw) : Frames arity (rank t) where
  frame b := node (some b) hole

def pad (P : Program (rank t) X) : Padding P.rank where
  a := .original (some false)
  f := .original (some true)
  zero := rfl
  branch := Nat.le_refl _

variable (P : Program (rank t) X)

theorem old_eq (q : Term H) :
    P.extend.term ((old t).term q) = (pad P).pad.term q := by
  induction q with
  | hole => rfl
  | node b args ih =>
    simp only [old,Program.extend,Frames.term,sub] at *
    cases b
    · rw [Padding.pad,Padding.sub_null]
      congr 1; funext i; exact nomatch i
    · rw [Padding.pad,Padding.sub_pair]
      unfold Padding.pair
      congr 1; funext i
      rcases two i with rfl | rfl <;> exact ih _

def box (t : Raw) (Y : Type) (i : Bool) : Pattern (rank t) (Y ⊕ V t) :=
  node none fun j =>
    ((old t).term (side i ((vars t).both.items.get j))).sub (fun h => hole (.inr h))

def boxG (f : V t × Bool → P.Ty) : P.Ty :=
  .node (.original none) fun j => f ((vars t).both.items.get j)

theorem box_inj {f g : V t × Bool → P.Ty} (e : boxG P f = boxG P g) : ∀ v, f v = g v := by
  intro v
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((vars t).both.complete v)
  rw [← hi]
  exact congrFun (eq_of_heq (Tree.node.inj e).2) i

def full : P.Ty := boxG P (fun z => solution (pad P).pad z.1)

theorem box_eval (i : Bool) (θ : Y ⊕ V t → P.Ty) :
    (P.extend.term (box t Y i)).eval θ =
    boxG P (fun p => ((pad P).pad.term (side i p)).eval (fun v => θ (.inr v))) := by
  rw [box,Frames.term]
  change eval _ ((node (rank := P.rank) (.original none) hole).sub _) = _
  rw [sub,eval,boxG]
  congr 1; funext j
  simp only [sub,← P.extend.sub_term,eval_sub,old_eq]
  rfl

theorem matched (i : Bool) (θ : Y → P.Ty) :
    (P.extend.term (box t Y i)).eval (Sum.elim θ (solution (pad P).pad)) = full P := by
  rw [box_eval,full]
  exact congrArg _ (funext (eval_side _ i))

theorem unique (i : Bool) (θ : Y ⊕ V t → P.Ty)
    (h : (P.extend.term (box t Y i)).eval θ = full P) :
    ∀ v, θ (.inr v) = solution (pad P).pad v := by
  rw [box_eval,full] at h
  intro v
  cases i <;> exact box_inj _ h (v,false)

theorem collision (θ ρ : Y ⊕ V t → P.Ty)
    (h : (P.extend.term (box t Y false)).eval θ = (P.extend.term (box t Y true)).eval ρ) :
    (P.extend.term (box t Y false)).eval θ = full P := by
  rw [box_eval,box_eval] at h
  have same := (common (pad P).pad (θ := fun v => θ (.inr v)) (ρ := fun v => ρ (.inr v))
    (box_inj _ h)).1
  rw [box_eval,same]
  exact congrArg _ (funext (eval_side _ false))

end JCA.Restricted.Grid
