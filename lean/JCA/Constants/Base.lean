import JCA.Colouring.Base

namespace JCA.Constants
open Pattern

variable {S I X : Type} {rank : S → Nat} {n : Nat}

/-- With no universal moves every tuple pattern is prefix legal.
    The row family may be empty. -/
theorem plain_iff (A : Alphabet rank) (D C : I → Constraint rank (Fin n)) :
    HasAnswer D C ↔ HasPrefixAnswer (fun _ => False) D C := by
  constructor
  · intro yes
    apply (prefix_patterns _ A _ _).mpr
    by_cases h : Nonempty I
    · obtain ⟨_,P,good⟩ :=
        (answers_are_patterns (Classical.choice h) Colouring.mem_indices D C).mp yes
      exact ⟨_,P,fun _ bad => bad.elim,good⟩
    · exact ⟨Fin n,hole,fun _ bad => bad.elim,fun i => (h ⟨i⟩).elim⟩
  · rintro ⟨B,E,_,ok⟩
    exact ⟨B,E,ok⟩

def atom (s : S) (zero : rank s = 0) : Tree rank :=
  .node s fun i => False.elim (by have := i.isLt; omega)

theorem atom_inj {a b : S} {za : rank a = 0} {zb : rank b = 0}
    (eq : atom a za = atom b zb) : a = b := (Tree.node.inj eq).1

theorem as_leaf {t : Pattern rank X} {x : X} {ρ : X → Tree rank}
    {s} {h : rank s = 0} (eval : t.eval ρ = atom s h) (occ : occurs x t) :
    t = .hole x := by
  cases t with
  | hole y => exact congrArg hole (Eq.symm (show x = y from occ))
  | node g args =>
    have gs := (Tree.node.inj eval).1
    obtain ⟨i,_⟩ := occ
    have := i.isLt
    subst g
    omega

/-- Two constants suffice for the graph construction. Other symbols
    may have any rank. -/
structure Pair (rank : S → Nat) where
  a : S
  b : S
  za : rank a = 0
  zb : rank b = 0
  distinct : a ≠ b

namespace Pair
variable (K : Pair rank)

def light := atom K.a K.za
def dark := atom K.b K.zb

def alphabet : Alphabet rank := ⟨K.light,K.a,K.b,K.distinct⟩

theorem different : K.light ≠ K.dark := fun eq => K.distinct (atom_inj eq)

theorem variable_leaf {p : Pattern rank X} {ρ τ : X → Tree rank}
    (l : p.eval ρ = K.light) (d : p.eval τ = K.dark) :
    ∃ x, p = hole x := by
  cases p with
  | hole => exact ⟨_,rfl⟩
  | node => exact (K.distinct ((Tree.node.inj l).1.symm.trans (Tree.node.inj d).1)).elim

end Pair
end JCA.Constants
