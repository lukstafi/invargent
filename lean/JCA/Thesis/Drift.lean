import Std

/- Integer acceleration in the second review. The transition has constant
   drift in every observed row, for example M(x+d) = Mx + Md. -/
namespace JCA.Thesis.Drift

structure System (X J : Type) where
  next : X → X
  row : J → X → Int
  limit : J → Int
  rate : J → X → Int
  shift : ∀ j x, row j (next x) = row j x + rate j x
  constant : ∀ j x, rate j (next x) = rate j x

namespace System
variable {X J : Type} (D : System X J)

def Guard (x : X) := ∀ j, D.row j x ≤ D.limit j
def Invariant (x : X) := D.Guard x ∧ ∀ j, D.rate j x ≤ 0
def Safe : Nat → X → Prop
  | 0,x => D.Guard x
  | k+1,x => D.Guard x ∧ Safe k (D.next x)

theorem closed {x : X} (ok : D.Invariant x) : D.Invariant (D.next x) := by
  constructor
  · intro j
    rw [D.shift]
    have h := ok.1 j
    have rate := ok.2 j
    omega
  · intro j; rw [D.constant]; exact ok.2 j

theorem stages {k : Nat} {x : X} (ok : D.Safe k x) (j : J) (up : 0 < D.rate j x) :
    D.row j x + (k : Int) ≤ D.limit j := by
  induction k generalizing x with
  | zero => simpa using (show D.Guard x from ok) j
  | succ k ih =>
    have next := ih ok.2 ((D.constant j x).symm ▸ up)
    rw [D.shift] at next
    omega

theorem safe_iff (x : X) : (∀ k, D.Safe k x) ↔ D.Invariant x := by
  constructor
  · intro all
    refine ⟨all 0,?_⟩
    intro j
    by_cases down : D.rate j x ≤ 0
    · exact down
    · have := D.stages (all ((D.limit j - D.row j x).toNat + 1)) j (by omega)
      omega
  · intro h k
    induction k generalizing x with
    | zero => exact h.1
    | succ _ ih => exact ⟨h.1,ih _ (D.closed h)⟩

theorem greatest {P : X → Prop} (holds : ∀ z, P z → D.Guard z)
    (stable : ∀ z, P z → P (D.next z)) : ∀ x, P x → D.Invariant x := by
  intro x hx
  apply (D.safe_iff x).mp
  intro k
  induction k generalizing x with
  | zero => exact holds x hx
  | succ _ ih => exact ⟨holds x hx,ih _ (stable x hx)⟩

end System

def scalar : System (Int × Int) Unit where
  next p := (p.1+p.2,p.2)
  row _ p := p.1
  limit _ := 0
  rate _ p := p.2
  shift _ _ := rfl
  constant _ _ := rfl

theorem limit (x d : Int) : (∀ k, scalar.Safe k (x,d)) ↔ x ≤ 0 ∧ d ≤ 0 := by
  rw [scalar.safe_iff]
  exact ⟨fun h => ⟨h.1 (),h.2 ()⟩,fun h => ⟨fun _ => h.1,fun _ => h.2⟩⟩

theorem unit_rate (k : Nat) (x : Int) : scalar.Safe k (x,1) ↔ x + (k : Int) ≤ 0 := by
  induction k generalizing x with
  | zero => simp [System.Safe,System.Guard,scalar]
  | succ k ih =>
    change (scalar.Guard (x,1) ∧ scalar.Safe k (x+1,1)) ↔ _
    rw [ih]
    simp [System.Guard,scalar]
    omega

theorem strict (k : Nat) :
    ∃ p, scalar.Safe k p ∧ ¬ scalar.Safe (k+1) p := by
  refine ⟨(-(k : Int),1),(unit_rate k _).mpr (by omega),?_⟩
  intro h
  have := (unit_rate (k+1) _).mp h
  omega

end JCA.Thesis.Drift
