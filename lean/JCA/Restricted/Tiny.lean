import JCA.Restricted.Recover
import JCA.Restricted.Exact
import JCA.Branching.Reduction

namespace JCA.Restricted.Shallow
open Binary Binary.Signature Pattern Branching Programs
open Maximal.Relax (terms root_mem)

variable {X Y H : Type}

namespace Spec
variable (A : Spec X Y) [DecidableEq X] [DecidableEq Y]

local notation "P" => A.program
local notation "T" => A.program.Ty

theorem reduce (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.Inhabits P syms Γ inv ↔
      ∃ (H : Type) (q : X → (P).Term H), A.Accepts (inst q) := by
  rw [A.unpack]
  constructor
  · rintro ⟨H,Q,h⟩
    obtain ⟨q,ok⟩ := recover h
    exact ⟨_,q,ok⟩
  · rintro ⟨H,q,h⟩
    exact ⟨_,_,A.forward h⟩

theorem transfer {D C : Bool → Constraint arity X}
    (guard : ∀ i g, Holds (A.frame.rows D i) g ↔ ∃ b, A.main i b = g)
    (post : ∀ i b, Holds (A.frame.rows C i) (A.main i b) ↔ A.Check i b)
    (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.Inhabits P syms Γ inv ↔ HasAnswer D C := by
  rw [A.reduce,← A.frame.extension rfl,answers_are_patterns false A.xs.complete]
  apply exists_congr
  intro H
  apply exists_congr
  intro q
  constructor
  · intro h i
    constructor
    · obtain ⟨b,e⟩ := (h i).1
      exact ⟨_,e,(guard i _).mpr ⟨b,rfl⟩⟩
    · intro g mem pre
      obtain ⟨b,rfl⟩ := (guard i g).mp pre
      exact (post i b).mpr ((h i).2 b mem)
  · intro h i
    constructor
    · obtain ⟨g,mem,pre⟩ := (h i).1
      obtain ⟨b,rfl⟩ := (guard i g).mp pre
      exact ⟨b,mem⟩
    · exact fun b mem => (post i b).mp ((h i).2 _ mem ((guard i _).mpr ⟨b,rfl⟩))

end Spec

open Binary.Problem
variable {G I : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq H] [DecidableEq I] (E : R.Index)

attribute [local instance] Fixed.sameSlot

def spec : Spec R.Var (Coord H I) where
  xs := E.variables
  ys := E.coords
  k := Fixed.K E
  copy := .inl
  residual _ _ := rfl
  c i := (Separate.con E i).map (Fixed.K E i)

local notation "A" => spec E
local notation "B" => Spec.frame A
local notation "F" => Padding.pad B

theorem main_eq (i : Bool) (b : Coord H I → (A).program.Ty) :
    (A).main i b = fun v => ((F).term (Fixed.K E i v)).eval b := by
  funext v
  rw [Spec.main,Spec.old_eq]
  rfl

theorem guard (i : Bool) (g : R.Var → (A).program.Ty) :
    Holds ((B).rows E.D i) g ↔ ∃ b, (A).main i b = g := by
  simp only [main_eq]
  rw [Padding.rows,unpack_premise _ _ (B).pad_keeps]
  have slot (s : R.Slot) :
      ((F).term (Branching.rhs E.plan i s)).eval g =
        ((F).term (Fixed.K E i (.inr s))).eval (fun x => g (.inl x)) := by
    unfold Branching.rhs
    rw [← Fixed.subst_open]
    exact Fixed.read_sub F _ _ _
  simp only [slot]
  constructor
  · intro h
    refine ⟨fun c => g (.inl c),?_⟩
    funext x
    cases x with
    | inl c => rfl
    | inr s => exact (h s).symm
  · rintro ⟨b,rfl⟩ s
    rfl

theorem post (i : Bool) (b : Coord H I → (A).program.Ty) :
    Holds ((B).rows E.C i) ((A).main i b) ↔ (A).Check i b := by
  rw [main_eq,Padding.rows,Separate.singleton,Spec.Check,Spec.old_eq,Spec.old_eq]
  simp only [Frames.translate,Frames.eqn,List.map_cons,List.map_nil,Holds,List.mem_singleton,forall_eq]
  change _ ↔ ((F).term ((Separate.con E i).lhs.sub (Fixed.K E i))).eval b =
    ((F).term ((Separate.con E i).rhs.sub (Fixed.K E i))).eval b
  rw [← Frames.sub_term,← Frames.sub_term,eval_sub,eval_sub]

theorem transfer (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.Inhabits (A).program Spec.syms Γ inv ↔ HasAnswer E.D E.C :=
  (A).transfer (guard E) (post E) Γ inv

variable {J Z : Type} [DecidableEq J] [DecidableEq Z] [DecidableEq X]
    (M : Chains.System J Z X)

def compile := (spec M.compile).program

/-- Uniform height four and no sharing across indices *at the same
    time*. Box and the two checking symbols can have large arities. -/
theorem reduction (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    let p := compile M
    NoCross p ∧ p.rank .tag = 1 ∧ Bounded p 4 ∧
      (Core.Inhabits p Spec.syms Γ inv ↔ ∃ d, M.Solves d) ∧
      (HasPrefixAnswer p.univ p.premise p.conclusion ↔ ∃ d, M.Solves d) := by
  have t := (transfer M.compile Γ inv).trans M.reduction
  exact ⟨Spec.separate _,Spec.unary _,Spec.height _,t,
    (Equivalence.raw Spec.syms Γ inv _).trans t⟩

end JCA.Restricted.Shallow
