import Std

namespace InvarGenT.Rational

/-- The integer pair (a,b) denotes a + b√2. -/
structure Quad where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace Quad

def int (i : Int) : Quad := ⟨i,0⟩
def root : Quad := ⟨0,1⟩
def plus (x y : Quad) : Quad := ⟨x.a+y.a,x.b+y.b⟩
def times (x y : Quad) : Quad := ⟨x.a*y.a+2*(x.b*y.b),x.a*y.b+x.b*y.a⟩
def scale (i : Int) (x : Quad) : Quad := ⟨i*x.a,i*x.b⟩

theorem ext {x y : Quad} (a : x.a = y.a) (b : x.b = y.b) : x = y := by
  cases x; cases y; cases a; cases b; rfl

theorem comm (x y : Quad) : plus x y = plus y x := by
  apply ext <;> simp [plus,Int.add_comm]

theorem assoc (x y z : Quad) : plus (plus x y) z = plus x (plus y z) := by
  apply ext <;> simp [plus,Int.add_assoc]

theorem swap (x y z : Quad) : plus x (plus y z) = plus y (plus x z) := by
  rw [← assoc,comm x y,assoc]

theorem zero (x : Quad) : plus x (int 0) = x := by
  apply ext <;> simp [int,plus]

theorem add_int (i j : Int) : plus (int i) (int j) = int (i+j) := by
  apply ext <;> simp [plus,int]

theorem scale_zero (x : Quad) : scale 0 x = int 0 := by
  apply ext <;> simp [scale,int]

theorem scale_one (x : Quad) : scale 1 x = x := by
  apply ext <;> simp [scale]

theorem scale_add (i : Int) (x y : Quad) :
    scale i (plus x y) = plus (scale i x) (scale i y) := by
  apply ext <;> simp [scale,plus,Int.mul_add]

theorem add_scale (i j : Int) (x : Quad) :
    scale (i+j) x = plus (scale i x) (scale j x) := by
  apply ext <;> simp [scale,plus,Int.add_mul]

theorem scale_scale (i j : Int) (x : Quad) : scale i (scale j x) = scale (i*j) x := by
  apply ext <;> simp [scale,Int.mul_assoc]

theorem scale_swap (i j : Int) (x : Quad) : scale i (scale j x) = scale j (scale i x) := by
  rw [scale_scale,Int.mul_comm,scale_scale]

theorem scale_int (i j : Int) : scale i (int j) = int (i*j) := by simp [scale,int]

theorem scale_cancel {i : Int} (nz : 0 < i) {x y : Quad} :
    scale i x = scale i y ↔ x = y := by
  have notzero : i ≠ 0 := by omega
  constructor
  · intro h
    exact ext ((Int.mul_eq_mul_left_iff notzero).mp (congrArg a h))
      ((Int.mul_eq_mul_left_iff notzero).mp (congrArg b h))
  · exact congrArg _

theorem times_comm (x y : Quad) : times x y = times y x := by
  apply ext <;> simp [times,Int.mul_comm,Int.add_comm]

theorem times_assoc (x y z : Quad) : times (times x y) z = times x (times y z) := by
  apply ext <;> simp [times,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_left_comm,
    Int.mul_comm,Int.add_assoc,Int.add_left_comm,Int.add_comm]

theorem distribute (x y z : Quad) :
    times x (plus y z) = plus (times x y) (times x z) := by
  apply ext <;> simp [times,plus,Int.mul_add,Int.add_assoc,Int.add_left_comm,Int.add_comm]

theorem int_times (i : Int) (x : Quad) : times (int i) x = scale i x := by
  apply ext <;> simp [times,int,scale]

theorem scaled_left (i : Int) (x y : Quad) :
    times (scale i x) y = scale i (times x y) := by
  rw [← int_times,times_assoc,int_times]

theorem scaled_right (i : Int) (x y : Quad) :
    times x (scale i y) = scale i (times x y) := by
  rw [times_comm,scaled_left,times_comm]

theorem root_square : times root root = int 2 := by decide

/-- Multiply by 1 + √2. Both components then have the right sign
    after finitely many iterations. -/
def step (x : Quad) : Quad := ⟨x.a+2*x.b,x.a+x.b⟩

theorem step_int (x : Quad) : step x = times ⟨1,1⟩ x := by
  apply ext <;> simp [times,step,Int.add_comm]

theorem step_cancel {x y : Quad} (h : step x = step y) : x = y := by
  have ha := congrArg a h
  have hb := congrArg b h
  simp [step] at ha hb
  apply ext <;> omega

def turn : Nat → Quad → Quad
  | 0, x => x
  | n+1, x => step (turn n x)

theorem turn_add (m n : Nat) (x : Quad) : turn (m+n) x = turn m (turn n x) := by
  induction m with
  | zero => simp [turn]
  | succ m ih => rw [Nat.succ_add,turn,ih,turn]

theorem turn_plus (m : Nat) (x y : Quad) :
    turn m (plus x y) = plus (turn m x) (turn m y) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [turn,ih,step_int,distribute,← step_int,← step_int,turn,turn]

theorem turn_scale (m : Nat) (i : Int) (x : Quad) : turn m (scale i x) = scale i (turn m x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [turn,ih,step_int,scaled_right,← step_int,turn]

theorem turn_times (m : Nat) (x y : Quad) : turn m (times x y) = times (turn m x) y := by
  induction m with
  | zero => rfl
  | succ m ih => rw [turn,ih,step_int,← times_assoc,← step_int,turn]

theorem turn_cancel {m : Nat} {x y : Quad} (h : turn m x = turn m y) : x = y := by
  induction m with
  | zero => exact h
  | succ _ ih => exact ih (step_cancel h)

end Quad
end InvarGenT.Rational
