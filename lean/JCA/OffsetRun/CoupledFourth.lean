import JCA.OffsetRun.CoupledSize
import JCA.OffsetRun.Fourth

namespace JCA.OffsetRun.Coupled
open Offsets Polynomial
variable {S A : Type} {rank : S → Nat} {m : Nat} (s : Words.Signature rank)

def workGrowth : Growth budget := by
  let loop {x y : Nat → Nat} (a : Growth x) (b : Growth y) :=
    plus (times a (plus b (constant 4))) (constant 1)
  let c := plus (times (constant 2) linear) (constant 1)
  let p := plus (times (constant 64) c) (constant 1)
  let q := times (plus c (constant 1)) (times (constant 2) p)
  let fee := plus (loop q (constant 2)) (constant 48)
  let grid := plus (loop linear (loop c (plus fee (constant 1)))) (constant 32)
  let find := plus (times (times (constant 63) c)
    (plus (times (constant 5) p) (constant 6))) (constant 4)
  exact plus (plus (plus (times (constant 4) grid)
    (times (constant 240) linear)) (constant 25)) (plus find (constant 3))

def sizeGrowth : Growth space := by
  let c := plus (times (constant 2) linear) (constant 1)
  let p := plus (times (constant 64) c) (constant 1)
  let q := times (plus c (constant 1)) (times (constant 2) p)
  let v := times linear c
  let ids := plus (times (constant 3) linear) (times (constant 2) v)
  let row := plus (plus (times (constant 2) ids) (constant 2)) (times (constant 12) v)
  exact plus (plus row (times (constant 2) (times v q))) (times (constant 12) linear)

set_option maxRecDepth 4096 in
theorem work_degree (n : Nat) : budget n ≤ budget 1 * (n+1)^4 := workGrowth.le n

set_option maxRecDepth 4096 in
theorem space_degree (n : Nat) : space n ≤ space 1 * (n+1)^4 := sizeGrowth.le n

theorem limit (es : Words.System A (Fin m)) : extent es + 1 ≤ 6*(Direct.cells es+1) := by
  have := extent_le es
  unfold OffsetRun.groups at this
  omega

theorem compiled [Subsingleton A] (a : A) (mono : Monadic.Mono rank)
    (es : Words.System A (Fin m)) (alphabet : List S) :
    let l := Direct.cells es
    let out := execute s es
    out.2 ≤ budget 1 * 6^4 * (l+1)^4 ∧
    out.1.size alphabet ≤ alphabet.length + space 1 * 6^4 * (l+1)^4 ∧
    (out.1.Yes ↔ Words.Solvable es) := by
  intro l
  unfold execute
  refine BitRun.report (run s es) (Curve.scale work_degree (limit es))
    (fun p => p.size alphabet ≤ alphabet.length + space 1 * 6^4 * (l+1)^4 ∧
      (p.Yes ↔ Words.Solvable es)) ?_
  exact ⟨Nat.le_trans (allowed s es alphabet)
    (Nat.add_le_add_left (Curve.scale space_degree (limit es)) _),reduction s a mono es⟩

end JCA.OffsetRun.Coupled
