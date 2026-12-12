import JCA.RationalReplay.Spec

namespace JCA.RationalWire
open RationalReplay
variable {X Q Y : Type}

open Rational
variable {S : Type} {rank : S → Nat}

/-- The input consists of four pairs of finite terms. -/
structure Plain (rank : S → Nat) (Y : Type) where
  D : Bool → Eqn rank Y
  C : Bool → Eqn rank Y

def Plain.Yes (P : Plain rank Y) :=
  ∃ (H : Type) (E : Constraint rank (Y ⊕ H)),
    ∀ b, Satisfies [P.D b] [P.C b] (Rational.projects E)

structure Alphabet (rank : S → Nat) where
  a : S
  nullary : rank a = 0
  f : S
  binary : rank f = 2

namespace Alphabet

variable (L : Alphabet rank)

def pair (x y : Pattern rank Y) : Pattern rank Y :=
  .node L.f fun i => if i.val = 0 then x else y

def atom : Pattern rank Y := .node L.a fun i => False.elim (by have := i.isLt; have := L.nullary; omega)

def pack : Constraint rank Y → Eqn rank Y
  | [] => ⟨L.atom,L.atom⟩
  | e :: es => ⟨L.pair e.lhs (pack es).lhs,L.pair e.rhs (pack es).rhs⟩

theorem pair_eq (v : Y → Rational.Tree rank) (x y u w : Pattern rank Y) :
    eval v (L.pair x y) = eval v (L.pair u w) ↔ eval v x = eval v u ∧ eval v y = eval v w := by
  simp only [pair,eval]
  constructor
  · intro e
    have h := eq_of_heq (Rational.Tree.node.inj e).2
    exact ⟨congrFun h ⟨0,by rw [L.binary]; decide⟩,congrFun h ⟨1,by rw [L.binary]; decide⟩⟩
  · intro h
    apply congrArg
    funext i
    split <;> simp [h]

theorem holds (es : Constraint rank Y) (v : Y → Rational.Tree rank) :
    Rational.Holds [L.pack es] v ↔ Rational.Holds es v := by
  induction es with
  | nil => simp [Rational.Holds,pack]
  | cons e es ih =>
    simp only [Rational.Holds,List.forall_mem_singleton] at ih
    simp only [Rational.Holds,List.forall_mem_singleton,List.forall_mem_cons,pack,L.pair_eq,ih]

def plain (qs : List Q) (l r : Q → Pin rank X) (C D : Constraint rank (Q ⊕ X)) :
    Plain rank (Q ⊕ X) where
  D b := L.pack (premise qs (if b then r else l))
  C b := L.pack (if b then D else C)

theorem valid (qs : List Q) (l r : Q → Pin rank X) (C D : Constraint rank (Q ⊕ X)) :
    (L.plain qs l r C D).Yes ↔ Answer qs l r C D := by
  simp [Plain.Yes,plain,Answer,Bool.forall_bool,Satisfies,L.holds]

end Alphabet

end JCA.RationalWire
