import JCA.Restricted.Tiny
import JCA.Maximal.LocalSize

namespace JCA.Restricted.Shallow.Spec
open Programs Binary Thesis.Tuples

variable {X Y : Type} (A : Spec X Y)

/-- Repeated subterms count once per occurrence in the arity of the
    packing symbols. They share a field variable in Eᵢ. -/
def volume := sum A.roots size

theorem volume_eq : A.all.length = A.volume := by
  simp only [all,volume,sum,List.length_flatMap,Maximal.Relax.terms_length]

theorem widths (i : Bool) :
    A.rank (.inr ()) = A.xs.items.length + A.volume + 2 ∧
    A.rank (.inl (.inr i)) = A.ys.items.length + 2 * A.volume + 2 := by
  simp [rank,public,block,data,gates,Cover.sum,Separate.bits,volume_eq]
  omega

private theorem at_most {Z : Type} [DecidableEq Z] (xs : Cover Z) :
    (Fixed.enumerate xs).items.length ≤ xs.items.length :=
  length_bound (Fixed.enumerate xs).unique (fun y _ => xs.complete y)

attribute [local instance] Decision.termEq
variable [DecidableEq Y]

theorem fields (i : Bool) :
    A.program.rank (.field i) ≤ A.ys.items.length + A.volume + 1 ∧
    (A.program.gamma i).items.length ≤ 2 * (A.ys.items.length + A.volume) + 1 := by
  constructor
  · apply Nat.le_trans (at_most (A.data.sum Separate.one))
    simp [data,gates,Separate.one,Cover.sum,volume_eq,Nat.add_assoc]
  · apply Nat.le_trans (at_most (A.data.sum (A.data.sum Separate.one)))
    simp [data,gates,Separate.one,Cover.sum,volume_eq]
    omega

end JCA.Restricted.Shallow.Spec
