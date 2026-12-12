import JCA.TwoRigid.Base

namespace JCA.TwoRigid
open Chains
variable {C S : Type}

variable {X : Type}

abbrev Expression (C S X : Type) := Term (Symbol C S) X

/-- The guard keeps every written component visible even when
    the components themselves reduce to single states. -/
def pack (f : X → Expression C S X) : List X → Expression C S X
  | [] => .leaf (.inl .guard)
  | x::xs => .fork (.fork (.leaf (.inl .guard)) (f x)) (pack f xs)

namespace Spec
variable (P : Spec C S)

theorem guarded (b : Bool) (l r : Raw C S) :
    P.join b (P.join b (.leaf .guard) l) r = .fork (.fork (.leaf .guard) l) r := by
  cases b <;> rfl

theorem pack_cons (f : X → Expression C S X) (d : X → Raw C S) (b : Bool) (x : X)
    (xs : List X) :
    P.read b (value d (pack f (x::xs))) =
      .fork (.fork (.leaf .guard) (P.read b (value d (f x)))) (P.read b (value d (pack f xs))) :=
  P.guarded b _ _

theorem packed (f g : X → Expression C S X) (d : X → Raw C S) (b : Bool) (xs : List X) :
    P.read b (value d (pack f xs)) = P.read b (value d (pack g xs)) ↔
      ∀ x ∈ xs, P.read b (value d (f x)) = P.read b (value d (g x)) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih => simp [pack_cons,ih]

end Spec

inductive Name
  | check (i : Bool)
  | emit (b : Bool)
  | tail (b i : Bool)
  deriving DecidableEq

def names : Binary.Cover Name where
  items := [.check false,.check true,.emit false,.emit true,
    .tail false false,.tail false true,.tail true false,.tail true true]
  complete := by
    rintro ((_ | _)|(_ | _)|⟨(_ | _),(_ | _)⟩) <;> simp

def var (n : Name) : Expression C S Name := .leaf (.inr n)

namespace Spec
variable (P : Spec C S) (x : Data C)

def rhs : Bool → Name → Expression C S Name
  | false, .check _ | false, .emit _ => var (.check false)
  | false, .tail b i => .leaf (.inl (.ok b i))
  | true, .check i => .leaf (.inl (.check i P.accept))
  | true, .tail b _ => var (.tail b false)
  | true, .emit b =>
    let u := var (.tail b false)
    .fork (if b then u else .fork (TreeTest.literal (dst b x)) u) u

def Conditions (d : Name → Raw C S) := ∀ side n,
  P.read side (d n) = P.read side (value d (P.rhs x side n))

end Spec

end JCA.TwoRigid
