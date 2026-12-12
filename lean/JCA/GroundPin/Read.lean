import JCA.GroundPin.Spine

namespace JCA.GroundPin
open Pattern Partition LinearExamples
variable {S H : Type} {rank : S → Nat}

namespace Alphabet
variable (A : Alphabet rank) {p : Pattern rank H} {x : H} {lo hi : H → Tree rank}

theorem bare {k : Nat} (pos : 0 < k) (low : p.eval lo = A.base)
    (high : p.eval hi = A.spine k) : ∃ x, p = hole x := by
  cases p with
  | hole x => exact ⟨x,rfl⟩
  | node g xs =>
    have eq : g = A.a := (Tree.node.inj low).1
    cases k with
    | zero => omega
    | succ t => exact (A.diff ((Tree.node.inj high).1.symm.trans eq)).elim

theorem at_base (occ : occurs x p) (high : p.eval hi = A.base) :
    hi x = A.base := by
  cases p with
  | hole y => cases (show x = y from occ); exact high
  | node g xs =>
    obtain ⟨i,_⟩ := occ
    have eq : g = A.a := (Tree.node.inj high).1
    have zero := (congrArg rank eq).trans A.zero
    have := i.isLt
    omega

/-- Every changing marker in an output has to lie on its single
    high spine. The low tree can branch arbitrarily off that path. -/
theorem shift {k t : Nat} (pos : 0 < t) (low : lo x = A.base) (high : hi x = A.spine t)
    (occ : occurs x p) (value : p.eval hi = A.spine k) :
    A.length (p.eval lo) + t = k := by
  induction p generalizing k with
  | hole y =>
    cases (show x = y from occ)
    change hi x = _ at value
    have e := congrArg A.length (high.symm.trans value)
    rw [length_spine,length_spine] at e
    rw [eval,low,length_base,Nat.zero_add,e]
  | node g xs ih =>
    have ne := A.positive pos
    cases k with
    | zero => exact (ne (high.symm.trans (A.at_base occ value))).elim
    | succ k =>
      obtain ⟨i,oi⟩ := occ
      obtain rfl := (Tree.node.inj value).1
      have eq : (xs i).eval hi = if i = A.first then A.spine k else A.base :=
        congrFun (eq_of_heq (Tree.node.inj value).2) i
      split at eq
      · subst i
        have s := ih A.first oi eq
        rw [eval,length_node]
        omega
      · exact (ne (high.symm.trans (A.at_base oi eq))).elim

end Alphabet

end JCA.GroundPin
