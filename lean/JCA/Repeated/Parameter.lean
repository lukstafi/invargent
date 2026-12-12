import JCA.Repeated.SREU

namespace JCA.Repeated.Rigid
open Chains History Binary Sym

variable {A B U : Type} (D : Diagram A B U)
  (as : Cover A) (bs : Cover B) (us : Cover U) (a : A) (b : B)

/-- Restore the input variable to the five rigid equations. None is
    the input. Some false and some true name the two histories. -/
def parameter : System Index (Sym A B U) (Option Bool) where
  goals := goals
  constants := constants as bs us
  variables := roles
  base := raw a
  rules := hypotheses D as bs us a b
  lhs
    | .moves | .check | .before => .leaf (.inr (some false))
    | .configs => .leaf (.inr (some true))
    | .after => .fork (.leaf (.inr none)) (.leaf (.inr (some false)))
  rhs
    | .moves => .leaf (.inl (raw a))
    | .configs => .leaf (.inl (seen b))
    | .check => .leaf (.inl (chk D.good))
    | .before | .after => .leaf (.inr (some true))

theorem specialize {d : Option Bool → Data (Sym A B U)} {start : T B}
    (pin : d none = data seen start) :
    (parameter D as bs us a b).Solves d ↔
    (system D as bs us a b start).Solves (fun i => d (some i)) := by
  apply forall_congr'
  intro i
  cases i with
  | after =>
    change Equates _ (.fork (d none) _) _ ↔ Equates _
      (.fork (value (fun i => d (some i)) (literal (data seen start))) _) _
    rw [evaluate,pin]
    rfl
  | _ => rfl

theorem parameter_iff (start : T B) :
    (∃ d, (parameter D as bs us a b).Solves d ∧ d none = data seen start) ↔ D.Shift start := by
  rw [← reduction D as bs us a b]
  constructor
  · rintro ⟨d,h,pin⟩
    exact ⟨_,(specialize D as bs us a b pin).mp h⟩
  · rintro ⟨d,h⟩
    let e (i : Option Bool) := i.elim (data (C := Sym A B U) seen start) d
    have pin : e none = data seen start := rfl
    exact ⟨e,(specialize D as bs us a b pin).mpr h,pin⟩

def size {C : Type} : Data C → Nat
  | .leaf _ => 1
  | .fork l r => size l + size r + 1

theorem data_inj {C : Type} {f : A → C} (one : ∀ x y, f x = f y → x = y)
    {s t : T A} (h : data f s = data f t) : s = t := by
  induction s generalizing t with
  | atom a =>
    cases t with
    | atom b => exact congrArg T.atom (one a b (Data.leaf.inj h))
    | pair => contradiction
  | pair l r ih jh =>
    cases t with
    | atom => contradiction
    | pair s t =>
      obtain ⟨hl,hr⟩ := Data.fork.inj h
      rw [ih hl,jh hr]

end JCA.Repeated.Rigid
