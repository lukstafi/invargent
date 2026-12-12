import JCA.Arithmetic.Drop
import JCA.Arithmetic.Separation

namespace JCA.Arithmetic

variable {m N : Nat}

theorem eval_linear (q : Form m) : Linear (fun v => eval v q) := by
  have eq : (fun v => eval v q) =
      fun v : Vec (Var m) => (q.map (fun t => t.1 * v t.2)).sum := by
    funext v
    induction q with
    | nil => rfl
    | cons t ts ih => cases t; simp [eval,ih]
  rw [eq]
  exact form_linear q

def rowCone (rs : Rows m) : Cone (Var m) rs.length where
  slack := Fin.cases (fun v => v .den) (fun i v => eval v (rs.get i))
  linear := by
    intro i
    cases i using Fin.cases with
    | zero => exact coordinate_linear _
    | succ i => exact eval_linear _
  hull _ := True
  add _ _ := trivial
  extrapolate := by intros; trivial

theorem good_iff (rs : Rows m) (v : Vec (Var m)) :
    (rowCone rs).Good v ↔ 0 < v .den ∧ Holds v rs := by
  constructor
  · rintro ⟨_,pos,ok⟩
    refine ⟨pos,?_⟩
    intro q mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact ok i.succ
  · rintro ⟨pos,ok⟩
    refine ⟨trivial,pos,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact Int.le_of_lt pos
    | succ i => exact ok _ (rs.get_mem i)

/-- A single homogeneous matrix computes every output coordinate.
    It must implement the public update and admit the new private tuple. -/
structure Uniform (rs : Rows m) (step : Vec (Var m) → Vec (Var m)) : Prop where
  matrix : ∀ i, Linear (fun v => step v i)
  advance : ∀ v, 0 < v .den → Holds v rs → Holds (step v) rs ∧
    ∃ k, 0 < k ∧ step v .den = k * v .den ∧
      step v .z = k * (v .z - v .den) ∧
      step v .x = k * (v .x - v .z - v .z + v .den)

variable {rs : Rows m} {step : Vec (Var m) → Vec (Var m)}

def Uniform.system (h : Uniform rs step) (safe : ∀ v, 0 < v .den → Holds v rs → 0 ≤ v .x) :
    Affine (Var m) rs.length where
  C := rowCone rs
  step := step
  z v := v .z
  x v := v .x
  linear := coordinate_linear _
  nextLinear i := ((rowCone rs).linear i).compose h.matrix
  guard v good := (good_iff rs v).mp good |>.elim (safe v)
  closed := by
    intro v good
    obtain ⟨pos,inRows⟩ := (good_iff rs v).mp good
    obtain ⟨new,k,positive,eq,_⟩ := h.advance v pos inRows
    exact (good_iff ..).mpr ⟨by rw [eq]; exact Int.mul_pos positive pos,new⟩
  update := by
    intro v good
    obtain ⟨pos,inRows⟩ := (good_iff rs v).mp good
    exact (h.advance v pos inRows).2

theorem Uniform.lower (h : Uniform rs step)
    (safe : ∀ v, 0 < v .den → Holds v rs → 0 ≤ v .x)
    (cover : ∃ w, Holds (value 1 N ((N : Int)*N) w) rs) :
    N < rs.length*rs.length := by
  obtain ⟨w,feasible⟩ := cover
  apply Affine.strict_lower (L := h.system safe) (v := value 1 N ((N : Int)*N) w)
  refine ⟨(good_iff ..).mpr ⟨show (0 : Int) < 1 by decide,feasible⟩,?_,?_⟩
  · exact (Int.mul_one _).symm
  · exact (Int.mul_one _).symm

theorem rows_guard (m : Nat) (v : Vec (Var m)) (pos : 0 < v .den)
    (inRows : Holds v (rows m)) : 0 ≤ v .x := by
  let w := fun i => v (.priv i)
  have eq : value (v .den) (v .z) (v .x) w = v := by
    funext i; cases i <;> rfl
  have h := (rows_project m (v .den) (v .z) (v .x)).mp ⟨w,by rw [eq]; exact inRows⟩
  exact (capped_typing _).guard pos h

private theorem growth (m : Nat) (large : 9 ≤ m) : (2*m+3)*(2*m+3) ≤ 2^m := by
  induction large with
  | refl => decide
  | @step n le ih =>
    rw [Nat.pow_succ]
    have : 81 ≤ n*n := Nat.mul_le_mul le le
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      at ih ⊢
    omega

theorem no_uniform (large : 9 ≤ m) (step : Vec (Var m) → Vec (Var m)) :
    ¬ Uniform (rows m) step := by
  intro h
  have cover : ∃ w, Holds (value 1 (2^m : Nat) ((↑(2^m : Nat) : Int)*(2^m : Nat)) w) (rows m) :=
    (rows_project ..).mpr (capped_covers _)
  have small := h.lower (rows_guard m) cover
  rw [(rows_size m).1] at small
  exact Nat.not_lt_of_ge (growth m large) small

theorem no_uniform_1024 (step : Vec (Var 10) → Vec (Var 10)) :
    ¬ Uniform (rows 10) step := no_uniform (by decide) step

end JCA.Arithmetic
