import JCA.Restricted.FixedRows

namespace JCA.Restricted.Wide
open Binary Binary.Problem Binary.Signature Pattern Branching Programs Grid

variable {G I H X S : Type} {L : Layout (G ⊕ I)} {R : Problem L H} {r : S → Nat}

abbrev Template (H I : Type) := Bool → Coord H I → Term (Option (H ⊕ I))

def Fits (R : Problem L H) (l : I → Source L H) (A : Template H I) (t : Raw) :=
  ∀ i y, (A i y).sub (fun z => z.elim (lift (ground t)) hole) = Fixed.U R l i y

def raiseCoord : Coord H I → Coord (Option H) I := Sum.map some id

def shift : H ⊕ I → Option H ⊕ I := Sum.map some id

theorem raised (R : Problem L H) (l : I → Source L H) (i : Bool) (y : Coord H I) :
    Fixed.U (Spare.add R) (Spare.goals l) i (raiseCoord y) =
      (Fixed.U R l i y).sub (fun h => hole (shift h)) := by
  rcases y with h | ⟨j,_|_⟩
  · rfl
  · rfl
  · change embed (Fixed.start _ _ i j) = (embed (Fixed.start R l i j)).sub _
    refine Eq.trans ?_ (Fixed.sub_embed (Fixed.start R l i j) (fun h => .hole (shift h)))
    unfold Fixed.start
    simp only [Spare.add,Spare.goals]
    split
    · rw [cell_sub,encode_sub,Spare.encode_raise]; rfl
    · rfl

def plug (t : Raw) (q : Term (Option X)) : Pattern (Grid.rank t) (X ⊕ V t) :=
  (old t).term (q.sub (fun h => hole (h.elim (.inr (root t)) .inl)))

def U (A : Template H I) (t : Raw) (i : Bool) :
    Coord (Option H) I → Pattern (Grid.rank t) ((H ⊕ I) ⊕ V t)
  | .inl none => box t _ i
  | .inl (some x) => plug t (A i (.inl x))
  | .inr p => plug t (A i (.inr p))

theorem constant {k : S → Nat} (F : Frames arity k) (a : T) (ρ : X → Tree k) :
    (F.term (lift a)).eval ρ = F.tree a := by
  induction a with
  | node g args ih =>
    rw [lift,Frames.term,eval_sub,Frames.tree]
    simp only [ih]

variable (E : R.Index) (l : I → Source L H) (A : Template H I) (t : Raw)

def program [DecidableEq H] [DecidableEq I] : Program (Grid.rank t) (Spare.add R).Var where
  xs := Fixed.variables (Spare.index E)
  β _ := Coord (Option H) I
  γ _ := (H ⊕ I) ⊕ V t
  beta _ := Fixed.enumerate (Spare.index E).coords
  gamma _ := Fixed.enumerate ((E.data.sum E.goals).sum (Grid.vars t))
  K i v := (old t).term (Fixed.K (Spare.index E) i v)
  U := U A t

variable [DecidableEq H] [DecidableEq I]

local notation "P" => program E A t
local notation "F" => Padding.pad (Grid.pad P)

theorem guard (i : Bool) (g : (P).Indices) :
    Holds (Spare.D (Grid.pad P) (Spare.index E) l i) g ↔
      ∃ b, (P).introIndices i b = g := by
  rw [Spare.D,Padding.rows,Fixed.guard _ _ _ (Grid.pad P).pad_keeps]
  apply exists_congr
  intro b
  have eq : (P).introIndices i b =
      fun v => ((F).term (Fixed.K (Spare.index E) i v)).eval b :=
    funext fun _ => congrArg (eval b) (old_eq P _)
  rw [eq]

theorem on_old (fits : Fits R l A t) (i : Bool) (y : Coord H I)
    (θ : (H ⊕ I) ⊕ V t → (P).Ty) (c : Option H ⊕ I → (P).Ty)
    (same : ∀ x, θ (.inl x) = c (shift x))
    (connected : θ (.inr (root t)) = solution F (root t)) :
    (P).useIndices i θ (raiseCoord y) =
    ((F).term (Fixed.U (Spare.add R) (Spare.goals l) i (raiseCoord y))).eval c := by
  have eq : (P).U i (raiseCoord y) = plug t (A i y) := by cases y <;> rfl
  rw [Program.useIndices,eq,plug,old_eq,raised,← fits]
  simp only [← Frames.sub_term,eval_sub]
  apply congr_eval
  rintro (_|x) _
  · change θ (.inr (root t)) = (((F).term (lift (ground t))).eval _)
    rw [connected]
    exact (constant _ _ _).symm
  · exact same x

end JCA.Restricted.Wide
