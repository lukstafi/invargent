import JCA.Arithmetic.Support
import JCA.Arithmetic.Walks

namespace JCA.Arithmetic

variable {A : Type} {s : Nat} {N n : Nat}

/-- Clear denominators of a rational affine map by multiplying all
    output coordinates by the same positive integer. -/
theorem Linear.compose {f : Vec A → Int} {g : Vec A → Vec A}
    (lin : Linear f) (matrix : ∀ i, Linear (fun v => g v i)) :
    Linear (fun v => f (g v)) where
  add u v := by
    have h : g (plus u v) = plus (g u) (g v) := funext fun i => (matrix i).add u v
    rw [h,lin.add]
  extrapolate k u v := by
    have h : g (extend k u v) = extend k (g u) (g v) :=
      funext fun i => (matrix i).extrapolate k u v
    rw [h,lin.extrapolate]

/-- One update must work on every feasible tuple. The observation x
    and the updated slacks must be linear in homogeneous coordinates.
    The allowed output scale can even depend on the tuple. -/
structure Affine (A : Type) (s : Nat) where
  C : Cone A s
  step : Vec A → Vec A
  z : Vec A → Int
  x : Vec A → Int
  linear : Linear x
  nextLinear : ∀ j, Linear (fun v => C.slack j (step v))
  guard : ∀ v, C.Good v → 0 ≤ x v
  closed : ∀ v, C.Good v → C.Good (step v)
  update : ∀ v, C.Good v → ∃ t, 0 < t ∧
    C.slack 0 (step v) = t*C.slack 0 v ∧
    z (step v) = t*(z v - C.slack 0 v) ∧
    x (step v) = t*(x v - z v - z v + C.slack 0 v)

namespace Affine

variable (L : Affine A s)

def Start (v : Vec A) (i : Fin (s+1)) := 0 < L.C.slack i v
def Edge (i j : Fin (s+1)) := L.C.Forces (fun v => L.C.slack j (L.step v)) i
def Finish (i : Fin (s+1)) := L.C.Forces L.x i

def run (v : Vec A) : Nat → Vec A
  | 0 => v
  | n+1 => L.step (run v n)

def Caller (N : Nat) (v : Vec A) := L.C.Good v ∧
  L.z v = N * L.C.slack 0 v ∧ L.x v = N * N * L.C.slack 0 v

variable {L} {v : Vec A}

theorem run_good (init : L.C.Good v) (n : Nat) : L.C.Good (L.run v n) := by
  induction n with
  | zero => exact init
  | succ n ih => exact L.closed _ ih

theorem run_positive (init : L.C.Good v) (n : Nat) (j : Fin (s+1)) :
    0 < L.C.slack j (L.run v n) ↔ ∃ i, L.Start v i ∧ Walk L.Edge n i j := by
  induction n generalizing j with
  | zero => simp [run,Start,Walk.zero_iff]
  | succ n ih =>
    have h := Cone.support_iff (L.nextLinear j)
      (fun u hu => (L.closed u hu).2.2 j) (run_good init n)
    rw [run,h]
    constructor
    · rintro ⟨k,pos,edge⟩
      obtain ⟨i,start,path⟩ := (ih k).mp pos
      exact ⟨i,start,Walk.snoc.mpr ⟨k,path,edge⟩⟩
    · rintro ⟨i,start,path⟩
      obtain ⟨k,pre,edge⟩ := Walk.snoc.mp path
      exact ⟨k,(ih k).mpr ⟨i,start,pre⟩,edge⟩

theorem guard_positive (init : L.C.Good v) (n : Nat) :
    0 < L.x (L.run v n) ↔ Accepted L.Edge (L.Start v) L.Finish n := by
  rw [Cone.support_iff L.linear L.guard (run_good init n)]
  constructor
  · rintro ⟨j,pos,final⟩
    obtain ⟨i,start,path⟩ := (run_positive init n j).mp pos
    exact ⟨i,j,start,path,final⟩
  · rintro ⟨i,j,start,path,final⟩
    exact ⟨j,(run_positive init n j).mpr ⟨i,start,path⟩,final⟩

theorem Caller.orbit (caller : L.Caller N v) (n : Nat) :
    L.z (L.run v n) = ((N : Int)-n) * L.C.slack 0 (L.run v n) ∧
    L.x (L.run v n) = ((N : Int)-n) * (N-n) * L.C.slack 0 (L.run v n) := by
  induction n with
  | zero => simpa [run] using caller.2
  | succ n ih =>
    obtain ⟨t,_,den,z,x⟩ := L.update _ (run_good caller.1 n)
    rw [run,z,x,den,ih.1,ih.2]
    simp only [Int.natCast_add,Int.natCast_one,Int.mul_sub,Int.sub_mul,
      Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega

theorem Caller.language (caller : L.Caller N v) (n : Nat) :
    Accepted L.Edge (L.Start v) L.Finish n ↔ n ≠ N := by
  rw [← guard_positive caller.1 n,(caller.orbit n).2]
  constructor
  · rintro h rfl
    simp at h
  · intro ne
    apply Int.mul_pos _ (run_good caller.1 n).2.1
    by_cases lt : n < N
    · exact Int.mul_pos (by omega) (by omega)
    · have pos : 0 < (n : Int)-N := by omega
      have := Int.mul_pos pos pos
      rw [show (N : Int)-n = -((n : Int)-N) by omega,Int.neg_mul,Int.mul_neg,Int.neg_neg]
      exact this

/-- The affine-opening lower bound with the sharpened last-gap constant.
    There are s inequality slacks and one vertex for the denominator. -/
theorem lower (caller : L.Caller N v) : N < (s+1)*(s+1) :=
  last_gap (fun h => (caller.language N).mp h rfl)
    (fun n lt => (caller.language n).mpr (by omega))

theorem lower_1024 (caller : L.Caller 1024 v) : 32 ≤ s := by
  have h := lower caller
  apply Nat.le_of_not_gt
  intro small
  have := Nat.mul_le_mul (show s+1 ≤ 32 by omega) (show s+1 ≤ 32 by omega)
  omega

end Affine
end JCA.Arithmetic
