import JCA.Restricted.Gates

namespace JCA.Restricted.Shallow
open Binary Binary.Signature Pattern Branching Programs
open Maximal.Relax (terms root_mem)

variable {X Y H : Type}

namespace Spec
variable (A : Spec X Y)
attribute [local instance] Decision.termEq

abbrev Sig := Tagged.Sig ⊕ Unit

def rank : Sig → Nat
  | .inl (.inl b) => arity b
  | .inl (.inr _) => A.block.both.items.length
  | .inr _ => A.public.items.length

def code : Frames arity A.rank where
  frame b := node (.inl (.inl b)) hole

def wrap {Z : Type} (i : Bool) (q : A.Block × Bool → Pattern A.rank Z) : Pattern A.rank Z :=
  node (.inl (.inr i)) fun j => q (A.block.both.items.get j)

def col (i : Bool) : A.Public → Pattern A.rank A.Field
  | .inl x => (A.code.term (A.gate (A.entry i x))).sub (fun z => hole (.inl z))
  | .inr (.inl v) => hole (.inl (.inr v))
  | .inr (.inr b) => if b = i then hole (.inr ()) else
    A.wrap i fun p => (A.code.term (A.slot i p.2 p.1)).sub (fun z => hole (.inl z))

def K (i : Bool) : Pattern A.rank A.Field :=
  node (.inr ()) fun j => A.col i (A.public.items.get j)

def U (i : Bool) : A.Field → Pattern A.rank A.Param
  | .inl z => hole (.inl z)
  | .inr _ => A.wrap i fun p => hole (.inr p.1)

def syms : Roster Sig :=
  Fixed.enumerate ((Separate.bits.sum Separate.bits).sum Separate.one)

variable [DecidableEq X] [DecidableEq Y]

def program : Program A.rank Unit where
  xs := ⟨[()],by simp,by simp⟩
  β _ := A.Field
  γ _ := A.Param
  beta _ := Fixed.enumerate (A.data.sum Separate.one)
  gamma _ := Fixed.enumerate (A.data.sum A.block)
  K i _ := A.K i
  U := A.U

theorem separate : NoCross A.program := by
  intro i
  refine ⟨fun _ _ _ _ _ => rfl,?_⟩
  change ∀ x y v, occurs v (A.U i x) → occurs v (A.U i y) → x = y
  rintro (x|_) (y|_) (v|_) <;> simp [U,wrap,occurs]
  exact fun a b => a.symm.trans b

theorem unary : A.program.rank .tag = 1 := rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem cut (v : A.Gate) :
    Decision.height ((A.code.term (A.gate v)).sub
      (fun z => hole (Sum.inl (β := Unit) z))) ≤ 2 := by
  rw [Wide.rename_height]
  rcases v with ⟨(y|⟨s,args⟩),h⟩
  · exact Nat.le_succ _
  · simp only [code,gate,Frames.term,sub]
    rw [← Decision.height_iff]
    intro j
    trivial

omit [DecidableEq X] [DecidableEq Y] in
theorem col_height (i : Bool) (x : A.Public) : Decision.height (A.col i x) ≤ 3 := by
  rcases x with x|(v|b)
  · exact Nat.le_succ_of_le (A.cut _)
  · exact Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2)
  rw [col]
  split
  · exact Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2)
  · rw [wrap,← Decision.height_iff]
    intro j
    rw [Decision.height_iff]
    change Decision.height ((A.code.term (A.slot i (A.block.both.items.get j).2
      (A.block.both.items.get j).1)).sub (fun z => hole (Sum.inl (β := Unit) z))) ≤ 2
    generalize A.block.both.items.get j = p
    rcases p with ⟨(x|v|v|_),(_|_)⟩ <;> first | exact A.cut _ | exact Nat.le_succ _

theorem height : Bounded A.program 4 := by
  intro i
  constructor
  · intro _
    change Decision.height (A.K i) ≤ 4
    rw [K,← Decision.height_iff]
    intro j
    rw [Decision.height_iff]
    exact A.col_height _ _
  · rintro (z|_)
    · exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
    · change Decision.height (A.wrap i (fun p => hole (Sum.inr (α := A.Data) p.1))) ≤ 4
      rw [wrap,← Decision.height_iff]
      intro j
      trivial

end Spec
end JCA.Restricted.Shallow
