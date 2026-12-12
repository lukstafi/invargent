import JCA.Restricted.Depth

namespace JCA.Restricted.Tagged
open Binary Binary.Problem Binary.Signature Pattern Branching Programs

/-- Two fixed tags force the same equality at every gate. -/
abbrev Sig := Bool ⊕ Bool

def rank : Sig → Nat
  | .inl b => arity b
  | .inr _ => 2

def alphabet : Roster Sig :=
  ⟨[.inl false,.inl true,.inr false,.inr true],by rintro ((_ | _) | (_ | _)) <;> simp,by simp⟩

theorem binary (s : Sig) : Tagged.rank s ≤ 2 := by
  rcases s with (_|_)|v
  · exact Nat.zero_le _
  · exact Nat.le_refl _
  · exact Nat.le_refl _

variable {G I H X Y : Type} {L : Layout (G ⊕ I)} {R : Problem L H} {t : Raw}

def old : Frames arity Tagged.rank where
  frame b := node (.inl b) hole

def pad (P : Program Tagged.rank X) : Padding P.rank where
  a := .original (.inl false)
  f := .original (.inl true)
  zero := rfl
  branch := Nat.le_refl _

variable (P : Program Tagged.rank X)

theorem old_eq (q : Term Y) :
    P.extend.term (old.term q) = (pad P).pad.term q := by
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

def tag (i : Bool) (p q : Pattern Tagged.rank Y) : Pattern Tagged.rank Y :=
  node (.inr i) (fun j => if j.val = 0 then p else q)

def mark (i : Bool) (p q : P.Term Y) :=
  node (rank := P.rank) (.original (.inr i)) (fun j => if j.val = 0 then p else q)

def key (i : Bool) (s u : P.Ty) : P.Ty :=
  .node (.original (.inr i)) (fun j => if j.val = 0 then s else u)

theorem key_inj {i j : Bool} {a b c d : P.Ty}
    (h : key P i a b = key P j c d) : i = j ∧ a = c ∧ b = d := by
  obtain ⟨eq,he⟩ := Tree.node.inj h
  obtain rfl := Sum.inr.inj (Symbol.original.inj eq)
  exact ⟨rfl,congrFun (eq_of_heq he) ⟨0,by exact Nat.zero_lt_succ _⟩,
    congrFun (eq_of_heq he) ⟨1,by exact Nat.lt_succ_self _⟩⟩

theorem key_eval (i : Bool) (p q : P.Term Y) (θ : Y → P.Ty) :
    (mark P i p q).eval θ = key P i (p.eval θ) (q.eval θ) := by
  rw [mark,eval,key]
  congr 1; funext j; split <;> rfl

theorem tag_eval (i : Bool) (p q : Pattern Tagged.rank Y) (θ : Y → P.Ty) :
    (P.extend.term (tag i p q)).eval θ =
    key P i ((P.extend.term p).eval θ) ((P.extend.term q).eval θ) := by
  simp only [Program.extend,tag,Frames.term,sub,eval,key]
  congr 1; funext j; split <;> rfl

abbrev Aux (t : Raw) := Grid.V t × Bool

abbrev Public (R : Problem L H) (t : Raw) := R.Var ⊕ (Aux t ⊕ Grid.V t)
abbrev Field (H I : Type) (t : Raw) := Coord H I ⊕ Aux t
abbrev Param (H I : Type) (t : Raw) := (H ⊕ I) ⊕ Grid.V t

def value (v : Grid.V t) : Public R t := .inr (.inl (v,false))
def test (v : Grid.V t) : Public R t := .inr (.inl (v,true))
def slot (v : Grid.V t) : Public R t := .inr (.inr v)

variable (E : R.Index) (A : Wide.Template H I) (t : Raw)

def K [DecidableEq I] (i : Bool) : Public R t → Pattern Tagged.rank (Field H I t)
  | .inl v => (old.term (Fixed.K E i v)).sub (fun x => hole (.inl x))
  | .inr (.inl p) => hole (.inr p)
  | .inr (.inr v) => tag i (hole (.inr (v,false))) (hole (.inr (v,false)))

def U (i : Bool) : Field H I t → Pattern Tagged.rank (Param H I t)
  | .inl y => old.term ((A i y).sub (fun z => hole (z.elim (.inr (Grid.root t)) .inl)))
  | .inr (v,false) => hole (.inr v)
  | .inr (v,true) =>
    tag i (hole (.inr v)) (old.term ((Grid.shape v).sub (fun w => hole (.inr w))))

def program [DecidableEq H] [DecidableEq I] : Program Tagged.rank (Public R t) where
  xs :=
    letI : DecidableEq R.Slot := Fixed.sameSlot
    Fixed.enumerate (E.variables.sum ((Grid.vars t).both.sum (Grid.vars t)))
  β _ := Field H I t
  γ _ := Param H I t
  beta _ := Fixed.enumerate (E.coords.sum (Grid.vars t).both)
  gamma _ := Fixed.enumerate ((E.data.sum E.goals).sum (Grid.vars t))
  K := K E t
  U := U A t

end JCA.Restricted.Tagged
