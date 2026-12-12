import JCA.PurePin.Bump

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

variable (A : Kit rank) (p : Int → Bool) (lo hi : H → Tree rank)

noncomputable def recolor (x : H) := bump A p (lo x) (A.length (hi x))

theorem literal (fixed : p 0 = false) : bump A p A.base 0 = A.base := by
  rw [GroundPin.Alphabet.base,bump_stop A p (Ne.symm A.diff),fixed]
  rfl

/-- Recolouring works simultaneously at every coordinate. At a shared
    parameter the two original valuations determine the same new tree. -/
theorem commute (fixed : p 0 = false) (t : Pattern rank H)
    {k : Nat} (ex : t.eval hi = A.spine k) :
    t.eval (recolor A p lo hi) = bump A p (t.eval lo) k := by
  induction t generalizing k with
  | hole x =>
    change hi x = _ at ex
    rw [eval,recolor,ex,A.length_spine,eval]
  | node g args ih =>
    cases k with
    | zero =>
      have eq : g = A.a := (Tree.node.inj ex).1
      subst g
      have constant (ρ : H → Tree rank) : (node A.a args).eval ρ = A.base := by
        rw [eval,GroundPin.Alphabet.base]
        congr 1
        funext i
        have := i.isLt
        have := A.zero
        omega
      rw [constant,constant]
      exact (literal A p fixed).symm
    | succ k =>
      obtain rfl := (Tree.node.inj ex).1
      rw [eval,eval,bump_g]
      congr 1
      funext i
      have e : (args i).eval hi = if i = A.first then A.spine k else A.base :=
        congrFun (eq_of_heq (Tree.node.inj ex).2) _
      split at e
      · rename_i yes
        rw [if_pos yes,show ((k+1 : Nat) : Int) - 1 = (k : Int) by omega]
        exact ih i e
      · rename_i no
        rw [if_neg no]
        exact ih i (k := 0) e

end JCA.PurePin
