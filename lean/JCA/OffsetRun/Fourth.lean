import JCA.OffsetRun.CurveSize

namespace JCA.OffsetRun.Curve
open Offsets Polynomial
variable {S A : Type} {rank : S → Nat} {m : Nat} (s : Words.Signature rank)

def workGrowth : Growth budget := by
  let loop {x y : Nat → Nat} (a : Growth x) (b : Growth y) :=
    plus (times a (plus b (constant 4))) (constant 1)
  let c := plus (times (constant 2) linear) (constant 1)
  let p := plus (times (constant 64) c) (constant 1)
  let q := times c (times (constant 2) p)
  let fee := plus (loop q (constant 2)) (constant 48)
  let grid := plus (loop linear (loop c (plus fee (constant 1)))) (constant 32)
  let find := plus (times (times (constant 63) c)
    (plus (times (constant 5) p) (constant 6))) (constant 4)
  exact plus (plus (plus (times (constant 4) grid)
    (times (constant 250) linear)) (constant 35)) (plus find (constant 3))

def sizeGrowth : Growth space := by
  let c := plus (times (constant 2) linear) (constant 1)
  let p := plus (times (constant 64) c) (constant 1)
  let q := times c (times (constant 2) p)
  let v := times linear c
  let ids := plus (times (constant 3) linear) (times (constant 2) v)
  let row := plus (plus (times (constant 2) ids) (constant 2)) (times (constant 12) v)
  exact plus (plus row (times (constant 2) (times v q))) (times (constant 9) linear)

set_option maxRecDepth 4096 in
theorem work_degree (n : Nat) : budget n ≤ budget 1 * (n+1)^4 := workGrowth.le n

set_option maxRecDepth 4096 in
theorem space_degree (n : Nat) : space n ≤ space 1 * (n+1)^4 := sizeGrowth.le n

theorem scale {f : Nat → Nat} (h : ∀ n, f n ≤ f 1 * (n+1)^4)
    {n c l : Nat} (le : n+1 ≤ c*(l+1)) :
    f n ≤ f 1 * c^4 * (l+1)^4 := by
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.le_trans (h n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))

theorem limit (es : Words.System A (Fin m)) : groups es + 1 ≤ 12*(Direct.cells es+1) := by
  have := extent_le es
  unfold OffsetRun.groups at this
  unfold groups
  omega

theorem compiled [Subsingleton A] (a : A) (mono : Monadic.Mono rank)
    (es : Words.System A (Fin m)) (alphabet : List S) :
    let l := Direct.cells es
    let out := execute s es
    out.2 ≤ budget 1 * 12^4 * (l+1)^4 ∧
    out.1.size alphabet ≤ alphabet.length + space 1 * 12^4 * (l+1)^4 ∧
    (out.1.Yes ↔ Words.Solvable es) := by
  intro l
  unfold execute
  refine BitRun.report (run s es) (scale work_degree (limit es))
    (fun p => p.size alphabet ≤ alphabet.length + space 1 * 12^4 * (l+1)^4 ∧
      (p.Yes ↔ Words.Solvable es)) ?_
  exact ⟨Nat.le_trans (allowed s es alphabet)
    (Nat.add_le_add_left (scale space_degree (limit es)) _),reduction s a mono es⟩

end JCA.OffsetRun.Curve
