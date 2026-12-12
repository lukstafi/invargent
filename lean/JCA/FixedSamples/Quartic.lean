import JCA.FixedSamples.Execute

namespace JCA.FixedSamples.Meter
open DAG

def Degree (l d x c : Nat) := x ≤ c * (l+1)^d

namespace Degree
variable {l x y a b d e : Nat}

theorem fixed (l d x : Nat) : Degree l d x x :=
  Nat.le_mul_of_pos_right x (Nat.pow_pos (Nat.succ_pos _))

theorem coordinate (h : x ≤ l) : Degree l 1 x 1 := by
  simp [Degree]; omega

theorem raise (h : Degree l d x a) (le : d ≤ e) : Degree l e x a :=
  Nat.le_trans h (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (Nat.succ_pos _) le))

theorem add (h : Degree l d x a) (i : Degree l d y b) : Degree l d (x+y) (a+b) := by
  unfold Degree
  rw [Nat.add_mul]
  exact Nat.add_le_add h i

theorem mul (h : Degree l d x a) (i : Degree l e y b) : Degree l (d+e) (x*y) (a*b) := by
  unfold Degree
  rw [Nat.pow_add,Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul h i

theorem scan (h : Degree l d x a) (i : Degree l e y b) :
    Degree l (d+e) (scanCost x y) (scanCost a b) :=
  (h.mul (i.add (fixed ..))).add (fixed ..)

private theorem setup_degree (hn : Degree l 1 x a) : Degree l 2 (setup x) (setup a) :=
  let probe := hn.scan (fixed l 0 1)
  hn.scan (probe.add probe)

private theorem fine_degree (p : Nat) {k k' : Nat} (hk : Degree l 1 k k')
    (hx : Degree l 1 x a) (hy : Degree l 1 y b) :
    Degree l 2 (fineCost x y p k) (fineCost a b p k') :=
  let probe := hy.scan (fixed l 0 1)
  let tests := hx.scan ((probe.add probe).add (fixed ..))
  tests.add (hx.scan (((fixed l 0 p).scan hk).add (fixed ..)))

private theorem middle_degree (p : Nat) {k k' : Nat} (hk : Degree l 1 k k')
    (hx : Degree l 1 x a) (hy : Degree l 1 y b) :
    Degree l 3 (middleCost x y p k) (middleCost a b p k') :=
  hx.scan ((fine_degree p hk hx hy).add (fixed ..))

private theorem table_degree (p : Nat) {k k' : Nat} (hk : Degree l 1 k k')
    (hx : Degree l 1 x a) (hy : Degree l 1 y b) :
    Degree l 4 (tableCost x y p k) (tableCost a b p k') :=
  hx.scan ((middle_degree p hk hx hy).add (fixed ..))

theorem decision_degree (p q : Nat) {k k' : Nat} (hk : Degree l 1 k k')
    (hx : Degree l 1 x a) (hy : Degree l 1 y b) :
    Degree l 4 (decisionCost x y p k q) (decisionCost a b p k' q) :=
  let setup := setup_degree hy
  let part := ((hy.raise (by decide : 1 ≤ 2)).add setup).add setup
  let domains := (fixed l 4 (endSize p)).add (hx.mul (fixed l 3 (midSize p)))
  let user := table_degree p hk hx hy
  (((part.raise (by decide)).add domains).add user).add (fixed ..)

end Degree

/-- The coefficient depends only on the number q of constants and m
    of samples. Each further level of the two nested partitions adds
    one power of the input size. -/
theorem quartic (x d c q m : Nat) :
    budget x d c q m ≤ budget 1 1 1 q m * (x+d+c+1)^4 := by
  let l := x+d+c
  have vars := Degree.coordinate (show x ≤ l by unfold l; omega)
  have pre := Degree.coordinate (show d ≤ l by unfold l; omega)
  have post := Degree.coordinate (show c ≤ l by unfold l; omega)
  have names : Degree l 1 (pointsCost x q) (pointsCost 1 q) :=
    ((vars.scan (Degree.fixed l 0 1)).add (Degree.fixed ..)).add vars
  have start := ((names.add (Degree.fixed l 1 (paletteCost q m))).add
    (pre.scan (Degree.fixed l 0 3))).add (post.scan (Degree.fixed l 0 3))
  have run := Degree.decision_degree (q^(m+1)) q (Degree.fixed l 1 (readCost m))
    (vars.add (Degree.fixed l 1 q)) (pre.add post)
  exact (start.raise (by decide : 1 ≤ 4)).add run

end JCA.FixedSamples.Meter

namespace JCA.FixedSamples
open Programs LinearExamples

/-- A quartic decision bound for each fixed signature and sample count.
    It covers rejection as well as acceptance. -/
theorem tractable {S X B : Type} {rank : S → Nat} [DecidableEq S] [DecidableEq X]
    (ss : Roster S) (xs : Roster X) (D C : Constraint rank X) (es : Samples rank X B)
    (only : ∀ s, rank s = 0) (base : Tree rank) (linear : Independent xs.items es) :
    ((execute ss xs D C es).1 ↔ Plain D C es) ∧
      (execute ss xs D C es).2 ≤ Meter.budget 1 1 1 ss.items.length es.length *
        (xs.items.length + D.length + C.length + 1)^4 :=
  ⟨execute_iff ss xs D C es only base linear,
    Nat.le_trans (execution ..).2 (Meter.quartic ..)⟩

end JCA.FixedSamples
