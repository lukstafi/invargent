import JCA.OffsetRun.Modular
import JCA.OffsetRun.Curves
import JCA.OffsetRun.Lengths

namespace JCA.OffsetRun
open Offsets
variable {n p : Nat}

/-- A scalar parameter passed to all the cells in a single run. -/
inductive Key
  | original
  | modular (p : Nat)
  | curve (p : Nat)
  | coupled (p : Nat)

def Curve.group (n i : Nat) := if 2*i < n then i else 0

def Curve.grid (p : Nat) (i : Fin n) (j : Port n) := mark p (group n i.val + 1) j.val

def Curve.arc (p : Nat) (i : Fin n) (j : Port n) :=
  (j.val+1)*(2*p) + (i.val+1)*((j.val+1)*(j.val+1)) % p

def Key.value : Key → Labels n
  | .original => tag
  | .modular p => Short.label p
  | .curve p => Curve.grid p
  | .coupled p => Curve.arc p

inductive Mode
  | original
  | modular

namespace Short

def modulus (n : Nat) := Primes.next (count n)
def cap (n : Nat) := 64*count n+1

theorem valid (n : Nat) :
    count n < modulus n ∧ modulus n ≤ cap n ∧ Primes.Prime (modulus n) :=
  Primes.next_ok (Nat.succ_pos _)

def peak (n : Nat) := count n * (2*(cap n * cap n))

theorem peak_mono {m : Nat} (h : n ≤ m) : peak n ≤ peak m := by
  have a : cap n ≤ cap m := Nat.add_le_add_right (Nat.mul_le_mul_left _ (count_mono h)) _
  exact Nat.mul_le_mul (count_mono h) (Nat.mul_le_mul_left _ (Nat.mul_le_mul a a))

theorem bound (i : Fin n) (j : Port n) : label (modulus n) i j ≤ peak n := by
  obtain ⟨_,h,hp⟩ := valid n
  let q := modulus n * modulus n
  have pos : 0 < modulus n := Nat.lt_trans (by decide) hp.1
  have low : code i j % q < q := Nat.mod_lt _ (Nat.mul_pos pos pos)
  have k := Nat.mul_le_mul_right (2*q) j.isLt
  rw [Nat.succ_mul] at k
  have top : count n * (2*q) ≤ peak n :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul h h))
  apply Nat.le_trans _ top
  unfold label
  unfold q at *
  omega

end Short

namespace Mode

def key : Mode → Nat → Key
  | .original, _ => .original
  | .modular, n => .modular (Short.modulus n)

def limit : Mode → Nat → Nat
  | .original, n => peak n
  | .modular, n => Short.peak n

def setup : Mode → Nat → Nat
  | .original, _ => 0
  | .modular, n => Primes.searchCost (count n) + 3

/-- Select the modulus once, before emitting the grid. -/
def prepare (mode : Mode) (n : Nat) : DAG.Run (key mode n) (setup mode n) :=
  match mode with
  | .original => ⟨.original,0,rfl,Nat.le_refl _⟩
  | .modular =>
    let t := Primes.search (count n)
    ⟨.modular t.result,t.ticks+3,congrArg Key.modular t.correct,Nat.add_le_add_right t.bound _⟩

theorem fresh (mode : Mode) (n : Nat) : Offsets.Fresh (n := n) (key mode n).value := by
  cases mode
  · exact fresh_tag n
  · exact Short.fresh (Short.valid n).2.2 (Short.valid n).1

theorem le (mode : Mode) (i : Fin n) (j : Port n) :
    (key mode n).value i j ≤ limit mode n := by
  cases mode
  · exact tag_le i j
  · exact Short.bound i j

end Mode

/-- Rendering needs a bounded label computation, independent of the
    argument used to read arithmetic values from the emitted rows. -/
structure Plan where
  key : Nat → Key
  limit : Nat → Nat
  setup : Nat → Nat
  prepare : ∀ n, DAG.Run (key n) (setup n)
  le : ∀ {n} i j, (key n).value (n := n) i j ≤ limit n

def Mode.plan (mode : Mode) : Plan := ⟨mode.key,mode.limit,mode.setup,mode.prepare,mode.le⟩

end JCA.OffsetRun
