import JCA.Twice.Shapes
import JCA.GroupRun.Counts

namespace JCA.Twice
open Words hiding wires
open PairWords
open GroupRun (mass stride ports_length port_count map_bound)
variable {A S : Type} {rank : S → Nat} {m k n : Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat)

def slots (n : Nat) := n+n+(n+2)*n*(n+1)

theorem wire_count (n : Nat) : (wires n).length = slots n := by
  simp only [wires,List.length_append,List.length_map,ports_length,LowerRun.indices_length,slots]
  have := port_count n
  omega

/-- Two units per coordinate, one per row and one per equation or
    constructor/variable occurrence. Example entries also carry their
    left coordinate and the equality sign. -/
def written (P : Wire n → Pattern rank Address) :=
  2 * slots n + 2 + mass (meet rank n) + mass (pins s b n) +
    mass ((wires n).map (term P))

def limit (n d : Nat) := 2 * slots n + 2 + n*(stride n*3) + n*(stride n*(n+4)) +
  slots n * cellCost n d

theorem limit_mono {n u d e : Nat} (hn : n ≤ u) (hd : d ≤ e) :
    limit n d ≤ limit u e := by
  simp only [limit,cellCost,slots,stride]
  repeat' first | assumption | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem bounded (t : Table A m k) (hn : t.Short) {d} (le : ∀ a, f a ≤ d) :
    written s b (t.pattern s b f) ≤ limit (extent m k) d := by
  have terms := map_bound (wires _) _ _ (t.cost s b f le hn)
  rw [wire_count] at terms
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (PairRun.meet_mass _) _) (PairRun.pins_mass s b _)) terms

theorem short (gs : Gates A m k) : (table gs).Short := by
  intro i w h
  cases i using Fin.addCases with
  | left => simp [table,Fin.addCases_left] at h
  | right j =>
    simp [table,Fin.addCases_right] at h
    subst w
    cases gs j <;> simp [word]

def space (l : Nat) := limit (19*l+1) l

open Polynomial in
def growth : Growth space := by
  change Growth (fun l => space l)
  simp only [space,limit,slots,cellCost,stride]
  repeat' first | exact linear | exact constant _ | apply plus | apply times

set_option maxRecDepth 4096 in
theorem degree (l) : space l ≤ space 1 * (l+1)^5 := growth.le l

theorem cost {d} (le : ∀ a, f a ≤ d) (es : System A (Fin m)) :
    written s b (compile s b f es) ≤ space 1 * (Direct.cells es+d+1)^5 := by
  apply Nat.le_trans _ (degree _)
  apply Nat.le_trans (bounded s b f (source es) (short _) le)
  apply limit_mono
  · simp only [Offsets.program,List.length_map,Normalize.gate_count,extent,Direct.cells]
    omega
  · omega

end JCA.Twice
