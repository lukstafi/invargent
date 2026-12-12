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
  | .inl (.inr _) => A.block.items.length
  | .inr _ => A.public.items.length

def code : Frames arity A.rank where
  frame b := node (.inl (.inl b)) hole

def wrap {Z : Type} (i : Bool) (q : A.Block → Pattern A.rank Z) : Pattern A.rank Z :=
  node (.inl (.inr i)) fun j => q (A.block.items.get j)

def col (i : Bool) : A.Public → Pattern A.rank A.Field
  | .inl x => (A.code.term (A.gate (A.entry i x))).sub (fun z => hole (.inl z))
  | .inr (.inl v) => hole (.inl (.inr v))
  | .inr (.inr b) => if b = i then hole (.inr ()) else
    A.wrap i fun p => hole (.inl (A.slot i p))

def K (i : Bool) : Pattern A.rank A.Field :=
  node (.inr ()) fun j => A.col i (A.public.items.get j)

def U (i : Bool) : A.Field → Pattern A.rank A.Param
  | .inl z => hole (.inl z)
  | .inr _ => A.wrap i fun p => (A.code.term (A.demand p)).sub (fun z => hole (.inr z))

def syms : Roster Sig :=
  Fixed.enumerate ((Separate.bits.sum Separate.bits).sum Separate.one)

variable [DecidableEq Y]

def program : Program A.rank Unit where
  xs := ⟨[()],by simp,by simp⟩
  β _ := A.Field
  γ _ := A.Param
  beta _ := Fixed.enumerate (A.data.sum Separate.one)
  gamma _ := Fixed.enumerate (A.data.sum (A.data.sum Separate.one))
  K i _ := A.K i
  U := A.U

theorem separate : NoCross A.program := by
  intro i
  refine ⟨fun _ _ _ _ _ => rfl,?_⟩
  change ∀ x y v, occurs v (A.U i x) → occurs v (A.U i y) → x = y
  have none (v : A.Data) : ¬ occurs (.inl v) (A.U i (.inr ())) := by
    rintro ⟨j,h⟩
    obtain ⟨z,_,e⟩ := (Pattern.occurs_sub _ _ _).mp h
    cases (show Sum.inl v = Sum.inr z from e)
  rintro (x|_) (y|_) (v|_) <;> first | exact fun _ _ => rfl | exact fun _ e => (none v e).elim |
    exact fun e _ => (none v e).elim | simp [U,occurs]
  exact fun a b => a.symm.trans b

theorem unary : A.program.rank .tag = 1 := rfl

omit [DecidableEq Y] in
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

omit [DecidableEq Y] in
theorem col_height (i : Bool) (x : A.Public) : Decision.height (A.col i x) ≤ 2 := by
  rcases x with x|(v|b)
  · exact A.cut _
  · exact Nat.le_succ _
  rw [col]
  split
  · exact Nat.le_succ _
  · rw [wrap,← Decision.height_iff]
    intro j
    trivial

omit [DecidableEq Y] in
theorem demand_height (p : A.Block) :
    Decision.height (A.code.term (A.demand p)) ≤ 2 := by
  rcases p with z|v|b
  · exact Nat.le_succ _
  · rw [demand,← Frames.sub_term]
    exact A.cut _
  · exact Nat.le_succ _

theorem height : Bounded A.program 3 := by
  intro i
  constructor
  · intro _
    change Decision.height (A.K i) ≤ 3
    rw [K,← Decision.height_iff]
    intro j
    rw [Decision.height_iff]
    exact A.col_height _ _
  · rintro (z|_)
    · exact Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)
    · change Decision.height (A.U i (.inr ())) ≤ 3
      rw [U,wrap,← Decision.height_iff]
      intro j
      rw [Decision.height_iff]
      exact Nat.le_trans (Nat.le_of_eq (Wide.rename_height _ _)) (A.demand_height _)

end Spec
end JCA.Restricted.Shallow
