import JCA.Restricted.Switch

namespace JCA.Restricted.Shallow
open Binary Binary.Signature Pattern Branching Programs
open Maximal.Relax (terms root_mem)

variable {X Y H : Type}

namespace Spec
variable (A : Spec X Y) [DecidableEq X] [DecidableEq Y]

local notation "P" => A.program
local notation "T" => A.program.Ty

def main (i : Bool) (b : Y → T) (x : X) := (A.old (A.k i x)).eval b

def Accepts (R : Relation (P).rank X) :=
  ∀ i, (∃ b, R (A.main i b)) ∧ ∀ b, R (A.main i b) → A.Check i b

@[simp] theorem known (i : Bool) (b : Y → T) (y : Y) : A.main i b (A.copy y) = b y := by
  rw [main,A.residual]; rfl

theorem read_main (i : Bool) (b : Y → T) (t : T) (x : X) :
    A.read i (A.full b) t (.inl x) = A.main i b x :=
  A.full_eq b (A.entry i x)

def expand (q : X → (P).Term H) : A.Public → (P).Term (Option H)
  | .inl x => (q x).sub (fun y => hole (some y))
  | .inr (.inl v) => (A.old v.val).sub (fun y => (q (A.copy y)).sub (fun j => hole (some j)))
  | .inr (.inr _) => hole none

theorem forward {q : X → (P).Term H} (ok : A.Accepts (inst q)) :
    A.Fits (inst (A.expand q)) := by
  intro i
  constructor
  · obtain ⟨b,θ,h⟩ := (ok i).1
    let t := A.marker i (A.full b)
    let ρ := fun j : Option H => j.elim t θ
    refine ⟨A.full b,t,ρ,?_⟩
    rintro (x|v|j)
    · rw [read_main,expand,eval_sub]; exact h x
    · have same (y) : ((q (A.copy y)).sub (fun j => hole (some j))).eval ρ = b y := by
        rw [eval_sub]
        exact (h _).symm.trans (A.known i b y)
      rw [expand,eval_sub,funext same]
      rfl
    · rw [read]; split <;> rfl
  · rintro u t ⟨θ,h⟩
    let b := fun y => u (.inl y)
    have value (y : Y) :
        ((q (A.copy y)).sub (fun j => hole (some j))).eval θ = b y :=
      (h (.inl (A.copy y))).symm.trans (A.copied _ _ _)
    have solved : u = A.full b := by
      funext p
      rcases p with y|v
      · rfl
      have eq := h (.inr (.inl v))
      rw [expand,eval_sub,funext value] at eq
      exact eq
    rw [solved] at h
    have post : A.Check i b := by
      apply (ok i).2
      refine ⟨fun j => θ (some j),fun x => ?_⟩
      have eq := h (.inl x)
      rw [read_main,expand,eval_sub] at eq
      exact eq
    have same : A.read i (A.full b) t (A.port i) =
        A.read i (A.full b) t (A.port (!i)) := (h _).trans (h (A.port (!i))).symm
    rw [test,fixed] at same
    rw [same,diagonal]
    exact ⟨rfl,post⟩

end Spec
end JCA.Restricted.Shallow
