import JCA.Restricted.Depth

namespace JCA.Restricted.Tagged
open Binary Binary.Problem Binary.Signature Pattern Branching Programs

/-- Every auxiliary symbol is unary. A pair of private tags for each
    subterm distinguishes its two occurrences in a case. -/
abbrev Sig (t : Raw) := Bool ⊕ Grid.V t × Bool

def rank (t : Raw) : Sig t → Nat
  | .inl b => arity b
  | .inr _ => 1

def alphabet (t : Raw) : Roster (Sig t) :=
  Fixed.enumerate ((Cover.mk Core.binary.items Core.binary.complete).sum (Grid.vars t).both)

theorem binary (t : Raw) (s : Sig t) : Tagged.rank t s ≤ 2 := by
  rcases s with (_|_)|v
  · exact Nat.zero_le _
  · exact Nat.le_refl _
  · exact Nat.le_succ _

variable {G I H X Y : Type} {L : Layout (G ⊕ I)} {R : Problem L H} {t : Raw}

def old (t : Raw) : Frames arity (Tagged.rank t) where
  frame b := node (.inl b) hole

def pad (P : Program (Tagged.rank t) X) : Padding P.rank where
  a := .original (.inl false)
  f := .original (.inl true)
  zero := rfl
  branch := Nat.le_refl _

variable (P : Program (Tagged.rank t) X)

theorem old_eq (q : Term Y) :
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

def tag (i : Bool) (v : Grid.V t) (p : Pattern (Tagged.rank t) Y) :=
  node (.inr (v,i)) (fun _ => p)

def mark (i : Bool) (v : Grid.V t) (p : P.Term Y) :=
  node (rank := P.rank) (.original (.inr (v,i))) (fun _ => p)

def key (i : Bool) (v : Grid.V t) (s : P.Ty) : P.Ty :=
  .node (.original (.inr (v,i))) (fun _ => s)

theorem key_inj {i j : Bool} {u v : Grid.V t} {a b : P.Ty}
    (h : key P i u a = key P j v b) : u = v ∧ i = j ∧ a = b := by
  obtain ⟨eq,he⟩ := Tree.node.inj h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (Symbol.original.inj eq))
  exact ⟨rfl,rfl,congrFun (eq_of_heq he) ⟨0,by exact Nat.zero_lt_succ _⟩⟩

abbrev Aux (t : Raw) := Grid.V t × Bool

abbrev Public (R : Problem L H) (t : Raw) := R.Var ⊕ (Aux t ⊕ Grid.V t)
abbrev Field (H I : Type) (t : Raw) := Coord H I ⊕ Aux t
abbrev Param (H I : Type) (t : Raw) := (H ⊕ I) ⊕ Grid.V t

def value (v : Grid.V t) : Public R t := .inr (.inl (v,false))
def test (v : Grid.V t) : Public R t := .inr (.inl (v,true))
def slot (v : Grid.V t) : Public R t := .inr (.inr v)

variable (E : R.Index) (A : Wide.Template H I) (t : Raw)

def K [DecidableEq I] (i : Bool) : Public R t → Pattern (Tagged.rank t) (Field H I t)
  | .inl v => ((old t).term (Fixed.K E i v)).sub (fun x => hole (.inl x))
  | .inr (.inl p) => hole (.inr p)
  | .inr (.inr v) => tag i v (hole (.inr (v,false)))

def U (i : Bool) : Field H I t → Pattern (Tagged.rank t) (Param H I t)
  | .inl y => (old t).term ((A i y).sub (fun z => hole (z.elim (.inr (Grid.root t)) .inl)))
  | .inr (v,false) => hole (.inr v)
  | .inr (v,true) =>
    tag i v ((old t).term ((Grid.shape v).sub (fun w => hole (.inr w))))

def program [DecidableEq H] [DecidableEq I] : Program (Tagged.rank t) (Public R t) where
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
