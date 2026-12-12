import JCA.OffsetRun.Common

namespace JCA.OffsetRun.Short
open Offsets Polynomial
variable {S A : Type} {rank : S → Nat} {m n : Nat} (s : Words.Signature rank)

def budget := work .modular
def space := allowance .modular

theorem space_mono (h : n ≤ m) : space n ≤ space m := by
  simp only [space,allowance,Mode.limit,width]
  have a := span_mono h
  have b := Nat.mul_le_mul a (peak_mono h)
  omega

theorem work_mono (h : n ≤ m) : budget n ≤ budget m := by
  have c := count_mono h
  have g : layerCost n (peak n) ≤ layerCost m (peak m) :=
    Nat.add_le_add_right (GroupRun.Loop.mono h (GroupRun.Loop.mono c
      (Nat.add_le_add_right (Nat.add_le_add_right (GroupRun.Loop.mono (peak_mono h)
        (Nat.le_refl _)) _) _))) _
  simp only [budget,work,Mode.setup,Mode.limit,Primes.searchCost]
  have a := Nat.mul_le_mul (Nat.mul_le_mul_left 63 c)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Nat.add_le_add_right (Nat.mul_le_mul_left 64 c) 1)) 6)
  omega

def workGrowth : Growth budget := by
  let loop {x y : Nat → Nat} (a : Growth x) (b : Growth y) :=
    plus (times a (plus b (constant 4))) (constant 1)
  let c := plus (times (constant 2) linear) (constant 1)
  let p := plus (times (constant 64) c) (constant 1)
  let q := times c (times (constant 2) (times p p))
  let fee := plus (loop q (constant 2)) (constant 48)
  let grid := plus (loop linear (loop c (plus fee (constant 1)))) (constant 32)
  let find := plus (times (times (constant 63) c)
    (plus (times (constant 5) p) (constant 6))) (constant 4)
  exact plus (plus (plus (times (constant 4) grid)
    (times (constant 190) linear)) (constant 20)) (plus find (constant 3))

def sizeGrowth : Growth space := by
  let c := plus (times (constant 2) linear) (constant 1)
  let p := plus (times (constant 64) c) (constant 1)
  let q := times c (times (constant 2) (times p p))
  let v := times linear c
  let ids := plus (times (constant 3) linear) (times (constant 2) v)
  let row := plus (plus (times (constant 2) ids) (constant 2)) (times (constant 12) v)
  exact plus (plus row (times (constant 2) (times v q))) (times (constant 9) linear)

set_option maxRecDepth 4096 in
theorem work_degree (n : Nat) : budget n ≤ budget 1 * (n+1)^5 := workGrowth.le n

set_option maxRecDepth 4096 in
theorem space_degree (n : Nat) : space n ≤ space 1 * (n+1)^5 := sizeGrowth.le n

theorem scale {f : Nat → Nat} (h : ∀ n, f n ≤ f 1 * (n+1)^5) (a k : Nat) :
    f (a*k+1) ≤ f 1 * (a+2)^5 * (k+1)^5 := by
  have le : a*k+1+1 ≤ (a+2)*(k+1) := by rw [Nat.mul_add,Nat.add_mul]; omega
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.le_trans (h _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))

def execute (es : Words.System A (Fin m)) := BitRun.record (runMode s .modular es)

theorem compiled [Subsingleton A] (a : A) (mono : Monadic.Mono rank)
    (es : Words.System A (Fin m)) (alphabet : List S) :
    let l := Direct.cells es
    let out := execute s es
    out.2 ≤ budget 1 * 8^5 * (l+1)^5 ∧
    out.1.size alphabet ≤ alphabet.length + space 1 * 8^5 * (l+1)^5 ∧
    (out.1.Yes ↔ Words.Solvable es) := by
  intro l
  unfold execute
  refine BitRun.report (runMode s .modular es)
    (Nat.le_trans (work_mono (extent_le es)) (scale work_degree 6 l))
    (fun p => p.size alphabet ≤ alphabet.length + space 1 * 8^5 * (l+1)^5 ∧
      (p.Yes ↔ Words.Solvable es)) ?_
  exact ⟨Nat.le_trans (allowed s .modular es alphabet) (Nat.add_le_add_left
    (Nat.le_trans (space_mono (extent_le es)) (scale space_degree 6 l)) _),mode_iff s .modular a mono es⟩

end JCA.OffsetRun.Short
