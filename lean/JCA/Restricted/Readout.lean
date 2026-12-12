import JCA.Restricted.Shallow

namespace JCA.Restricted.Shallow
open Binary Binary.Signature Pattern Branching Programs
open Maximal.Relax (terms root_mem)

variable {X Y H : Type}

namespace Spec
variable (A : Spec X Y) [DecidableEq X] [DecidableEq Y]

local notation "P" => A.program
local notation "T" => A.program.Ty

def frame : Padding (P).rank where
  a := .original (.inl (.inl false))
  f := .original (.inl (.inl true))
  zero := rfl
  branch := Nat.le_refl _

def old (t : Term H) := (P).extend.term (A.code.term t)

theorem old_eq (q : Term H) :
    A.old q = A.frame.pad.term q := by
  induction q with
  | hole => rfl
  | node b args ih =>
    simp only [old,code,Program.extend,Frames.term,sub] at *
    cases b
    · rw [Padding.pad,Padding.sub_null]
      congr 1; funext i; exact nomatch i
    · rw [Padding.pad,Padding.sub_pair]
      unfold Padding.pair
      congr 1; funext i
      rcases two i with rfl | rfl <;> exact ih _

def full (b : Y → T) : A.Data → T :=
  Sum.elim b (fun v => (A.old v.val).eval b)

theorem full_eq (b : Y → T) (v : A.Gate) :
    (A.old (A.gate v)).eval (A.full b) = (A.old v.val).eval b := by
  rcases v with ⟨(y|⟨s,args⟩),h⟩
  · rfl
  · simp only [gate,old,code,Program.extend,Frames.term,sub,eval]
    rfl

theorem solved {u : A.Data → T}
    (eq : ∀ v : A.Gate, u (.inr v) = (A.old (A.gate v)).eval u) :
    u = A.full (fun y => u (.inl y)) := by
  funext j
  cases j with
  | inl y => rfl
  | inr v =>
    obtain ⟨p,h⟩ := v
    induction p with
    | hole y => exact eq _
    | node s args ih =>
      rw [eq,full,Sum.elim_inr,← full_eq]
      apply congr_eval
      intro x occ
      unfold old at occ
      have hit := A.code.occurs_of_term ((P).extend.occurs_of_term occ)
      obtain ⟨j,e⟩ := hit
      change x = _ at e
      subst x
      exact ih j _

def key (i : Bool) (u : A.Block × Bool → T) : T :=
  .node (.original (.inl (.inr i))) fun j => u (A.block.both.items.get j)

def args (i : Bool) (u : A.Data → T) (p : A.Block × Bool) :=
  (A.old (A.slot i p.2 p.1)).eval u

def marker (i : Bool) (u : A.Data → T) := A.key i (A.args i u)

def Diagonal (i : Bool) (t : T) :=
  ∃ d : A.Block → T, t = A.key i (fun p => d p.1)

theorem key_inj {i : Bool} {u v : A.Block × Bool → T}
    (same : A.key i u = A.key i v) : u = v := by
  have e := eq_of_heq (Tree.node.inj same).2
  funext p
  obtain ⟨j,h⟩ := List.mem_iff_get.mp (A.block.both.complete p)
  exact h ▸ congrFun e j

def Check (i : Bool) (b : Y → T) :=
  (A.old (A.c i).lhs).eval b = (A.old (A.c i).rhs).eval b

theorem diagonal (i : Bool) (u : A.Data → T) :
    A.Diagonal i (A.marker i u) ↔
      u = A.full (fun y => u (.inl y)) ∧ A.Check i (fun y => u (.inl y)) := by
  constructor
  · rintro ⟨d,h⟩
    have eq (p : A.Block) : A.args i u (p,true) = A.args i u (p,false) := by
      rw [A.key_inj h]
    have fix := A.solved (u := u) (fun v => (eq (.inr (.inr (.inl v)))).symm)
    have ok := eq (.inr (.inr (.inr ())))
    rw [fix] at ok
    exact ⟨fix,ok⟩
  · rintro ⟨fix,h⟩
    let b := fun y => u (.inl y)
    rw [fix]
    refine ⟨fun p => A.args i (A.full b) (p,false),?_⟩
    apply congrArg (A.key i)
    funext p
    rcases p with ⟨(x|v|v|_),(_|_)⟩ <;> first | rfl | exact A.full_eq b v | exact h

end Spec
end JCA.Restricted.Shallow
