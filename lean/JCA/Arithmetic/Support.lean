import Std

namespace JCA.Arithmetic

/- Homogeneous integer coordinates represent rational tuples. Addition
   forms a weighted average. Extrapolation takes k copies of a tuple
   and subtracts one copy of another tuple before dehomogenizing. -/
abbrev Vec (A : Type) := A → Int

variable {A : Type} {s : Nat}

def plus (u v : Vec A) : Vec A := fun i => u i + v i
def extend (k : Int) (u v : Vec A) : Vec A := fun i => k * u i - v i

structure Linear (f : Vec A → Int) : Prop where
  add : ∀ u v, f (plus u v) = f u + f v
  extrapolate : ∀ k u v, f (extend k u v) = k * f u - f v

theorem coordinate_linear (i : A) : Linear (fun v : Vec A => v i) :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem form_linear (terms : List (Int × A)) :
    Linear (fun v : Vec A => (terms.map (fun t => t.1 * v t.2)).sum) := by
  induction terms with
  | nil => constructor <;> simp
  | cons t ts ih =>
    constructor
    · intro u v
      simp only [List.map_cons,List.sum_cons]
      rw [ih.add]
      simp only [plus,Int.mul_add]
      omega
    · intro k u v
      simp only [List.map_cons,List.sum_cons]
      rw [ih.extrapolate]
      simp only [extend,Int.mul_sub,Int.mul_add,
        Int.mul_left_comm,Int.mul_comm,Int.mul_assoc]
      omega

/-- Index 0 is the positive denominator. The other s slacks are
    nonnegative. The hull may impose additional affine equations. -/
structure Cone (A : Type) (s : Nat) where
  slack : Fin (s+1) → Vec A → Int
  linear : ∀ i, Linear (slack i)
  hull : Vec A → Prop
  add : ∀ {u v}, hull u → hull v → hull (plus u v)
  extrapolate : ∀ k {u v}, hull u → hull v → hull (extend k u v)

namespace Cone

variable (C : Cone A s)

def Good (v : Vec A) := C.hull v ∧ 0 < C.slack 0 v ∧ ∀ i, 0 ≤ C.slack i v

/-- One positive slack suffices to certify strict positivity of f. -/
def Forces (f : Vec A → Int) (i : Fin (s+1)) :=
  ∀ v, C.Good v → 0 < C.slack i v → 0 < f v

variable {C} {f : Vec A → Int} {u v : Vec A}

theorem Good.add (a : C.Good u) (b : C.Good v) : C.Good (plus u v) := by
  refine ⟨C.add a.1 b.1,?_,?_⟩
  · rw [(C.linear 0).add]
    exact Int.add_pos a.2.1 b.2.1
  · intro i
    rw [(C.linear i).add]
    exact Int.add_nonneg (a.2.2 _) (b.2.2 _)

/-- If no positive slack of v forces f, combine its counterexamples
    into one zero of f with at least the same positive slacks as v. -/
private theorem combine (point : C.Good v) (lin : Linear f)
    (valid : ∀ x, C.Good x → 0 ≤ f x)
    (none : ¬ ∃ i, 0 < C.slack i v ∧ C.Forces f i) :
    ∃ u, C.Good u ∧ f u = 0 ∧ ∀ i, 0 < C.slack i v → 0 < C.slack i u := by
  have counter (i : Fin (s+1)) (pos : 0 < C.slack i v) :
      ∃ w, C.Good w ∧ f w = 0 ∧ 0 < C.slack i w := by
    apply Classical.byContradiction
    intro absent
    apply none
    refine ⟨i,pos,?_⟩
    intro w hw active
    have := valid w hw
    have nz : f w ≠ 0 := fun eq => absent ⟨w,hw,eq,active⟩
    omega
  have step (is : List (Fin (s+1))) :
      ∃ u, C.Good u ∧ f u = 0 ∧ ∀ i ∈ is, 0 < C.slack i v → 0 < C.slack i u := by
    induction is with
    | nil =>
      obtain ⟨w,good,zero,_⟩ := counter 0 point.2.1
      exact ⟨w,good,zero,by simp⟩
    | cons i is ih =>
      obtain ⟨w,good,zero,tail⟩ := ih
      by_cases active : 0 < C.slack i v
      · obtain ⟨x,hx,zx,positive⟩ := counter i active
        refine ⟨plus x w,hx.add good,by rw [lin.add,zx,zero,Int.zero_add],?_⟩
        intro j mem hit
        rw [(C.linear j).add]
        rcases List.mem_cons.mp mem with rfl | later
        · have := good.2.2 j; omega
        · have := hx.2.2 j
          have := tail j later hit
          omega
      · refine ⟨w,good,zero,?_⟩
        intro j mem hit
        rcases List.mem_cons.mp mem with rfl | later
        · exact (active hit).elim
        · exact tail j later hit
  obtain ⟨w,good,zero,all⟩ := step (List.ofFn id)
  exact ⟨w,good,zero,fun i => all i (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩

private theorem large_factor (C : Cone A s) (v : Vec A) :
    ∃ k : Int, 0 < k ∧ ∀ i, C.slack i v < k := by
  have finite (is : List (Fin (s+1))) :
      ∃ k : Int, 0 < k ∧ ∀ i ∈ is, C.slack i v < k := by
    induction is with
    | nil => exact ⟨1,by decide,by simp⟩
    | cons i is ih =>
      obtain ⟨k,pos,big⟩ := ih
      refine ⟨k+(C.slack i v).natAbs,by omega,?_⟩
      intro j mem
      rcases List.mem_cons.mp mem with rfl | later
      · omega
      · have := big j later; omega
  obtain ⟨k,pos,big⟩ := finite (List.ofFn id)
  exact ⟨k,pos,fun i => big i (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩

/-- Slacks that vanish at u also vanish at v. Hence one may extrapolate
    a little beyond u on the line from v without leaving the polyhedron. -/
theorem extrapolate_good (a : C.Good u) (b : C.Good v)
    (support : ∀ i, 0 < C.slack i v → 0 < C.slack i u) :
    ∃ k : Int, 0 < k ∧ C.Good (extend k u v) := by
  obtain ⟨k,pos,big⟩ := C.large_factor v
  have positive (i : Fin (s+1)) (hit : 0 < C.slack i u) :
      0 < C.slack i (extend k u v) := by
    rw [(C.linear i).extrapolate]
    have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ C.slack i u by omega) (Int.le_of_lt pos)
    rw [Int.mul_one] at h
    have := big i
    omega
  refine ⟨k,pos,C.extrapolate _ a.1 b.1,positive 0 a.2.1,?_⟩
  intro i
  by_cases hit : 0 < C.slack i v
  · exact Int.le_of_lt (positive i (support i hit))
  · rw [(C.linear i).extrapolate]
    have := Int.mul_nonneg (Int.le_of_lt pos) (a.2.2 i)
    omega

/-- Boolean support version of the affine implication step. The proof
    does not require coefficients from a Farkas certificate. -/
theorem support_iff (lin : Linear f) (valid : ∀ x, C.Good x → 0 ≤ f x)
    (point : C.Good v) :
    0 < f v ↔ ∃ i, 0 < C.slack i v ∧ C.Forces f i := by
  constructor
  · intro positive
    apply Classical.byContradiction
    intro none
    obtain ⟨u,good,zero,support⟩ := combine point lin valid none
    obtain ⟨k,_,outside⟩ := extrapolate_good good point support
    have impossible := valid _ outside
    rw [lin.extrapolate,zero,Int.mul_zero] at impossible
    omega
  · rintro ⟨i,positive,forces⟩
    exact forces v point positive

end Cone
end JCA.Arithmetic
