import JCA.TreeTest.System
import JCA.Stacks.Machine

namespace JCA.StackLog
open Chains Stacks
variable {Q A : Type}

namespace Projection

variable {C : Type} (cs : Binary.Cover C) (f : C → Data C)

def apply : Data C → Data C
  | .leaf a => f a
  | .fork l r => .fork (apply l) (apply r)

def rules : List (Hyp C) := cs.items.map fun c => (.leaf c,f c)

theorem sound (closed : ∀ a, apply f (f a) = f a) {s t : Data C}
    (h : Equates (rules cs f) s t) : apply f s = apply f t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | fork _ _ ih jh => rw [apply,apply,ih,jh]
  | hyp e mem =>
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact (closed a).symm

theorem convert (t : Data C) : Equates (rules cs f) t (apply f t) := by
  induction t with
  | leaf a => exact .hyp (.leaf a,f a) (List.mem_map.mpr ⟨a,cs.complete _,rfl⟩)
  | fork _ _ ih jh => exact .fork ih jh

theorem equates_iff (closed : ∀ a, apply f (f a) = f a) (s t : Data C) :
    Equates (rules cs f) s t ↔ apply f s = apply f t := by
  refine ⟨sound cs f closed,fun h => ?_⟩
  have e := convert cs f s
  rw [h] at e
  exact .trans e (.symm (convert cs f t))

end Projection

end JCA.StackLog
