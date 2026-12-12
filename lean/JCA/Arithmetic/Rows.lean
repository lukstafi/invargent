import JCA.Arithmetic.Fold

namespace JCA.Arithmetic

/-- Sparse linear forms on two public coordinates and m private ones.
    The variable den carries the constant term after homogenization. -/
inductive Var (m : Nat) where
  | den | z | x
  | priv (i : Fin m)
deriving DecidableEq

abbrev Form (m : Nat) := List (Int × Var m)
abbrev Rows (m : Nat) := List (Form m)

variable {m n : Nat}

def value (d z x : Int) (w : Witness m) : Var m → Int
  | .den => d
  | .z => z
  | .x => x
  | .priv i => w i

def eval (env : Var m → Int) : Form m → Int
  | [] => 0
  | (a,v)::xs => a * env v + eval env xs

def Holds (env : Var m → Int) (rs : Rows m) := ∀ r ∈ rs, 0 ≤ eval env r

@[simp] theorem holds_cons {env : Var m → Int} {r : Form m} {rs : Rows m} :
    Holds env (r::rs) ↔ 0 ≤ eval env r ∧ Holds env rs := by
  simp [Holds]

/-- The two new inequalities constrain the next private index.
    The last two rows accumulate the affine changes to x. -/
def layers (m : Nat) : (n : Nat) → (Fin n → Fin m) → Var m → Form m → Rows m
  | 0, _, v, q => [q, (-1,v)::(-1,v)::(1,.den)::q]
  | n+1, f, v, q =>
    let c := ((2^n : Nat) : Int)
    let u := Var.priv (f 0)
    [(1,u),(-1,v),(c,.den)] ::
    [(1,u),(1,v),(-c,.den)] ::
    layers m n (fun i => f i.succ) u ((-c,v)::(-c,v)::(c*c,.den)::q)

def rows (m : Nat) : Rows m :=
  [(-1,.z),((2^m : Nat),.den)] :: layers m m id .z [(1,.x)]

theorem layers_spec (env : Var m → Int) (f : Fin n → Fin m) (v : Var m) (q : Form m) :
    Holds env (layers m n f v q) ↔
      Fold n (env .den) (env v) (eval env q) (fun i => env (.priv (f i))) := by
  induction n generalizing v q with
  | zero =>
    simp only [layers, holds_cons, Fold, eval, Int.one_mul, Int.neg_mul]
    rw [and_iff_left (show Holds env [] by simp [Holds])]
    exact and_congr Iff.rfl (by omega)
  | succ n ih =>
    simp only [layers, holds_cons, ih, Fold, eval, Int.one_mul, Int.neg_mul]
    have eq : ∀ c : Nat,
        (-(c * env v) + (-(c * env v) + (c * c * env .den + eval env q))) =
          advance (env .den) (env v) (eval env q) c := by
      intro c; unfold advance; omega
    rw [eq]
    exact and_congr (by omega) (and_congr (by omega) Iff.rfl)

theorem rows_spec (m : Nat) (d z x : Int) (w : Witness m) :
    Holds (value d z x w) (rows m) ↔ Opened m d z x w := by
  simp only [rows, holds_cons, layers_spec, Opened, eval, value, id_eq,
    Int.one_mul, Int.neg_mul, Int.add_zero]
  exact and_congr (by omega) Iff.rfl

theorem rows_project (m : Nat) (d z x : Int) :
    (∃ w, Holds (value d z x w) (rows m)) ↔ Capped (2^m) d z x := by
  simp only [rows_spec, projection]

theorem rows_child {d z x : Int} {w : Witness m}
    (h : Holds (value d z x w) (rows m)) (pos : 0 < d) :
    Holds (value d (z-d) (x-z-z+d) (tight m d (z-d))) (rows m) :=
  (rows_spec ..).mpr (((rows_spec ..).mp h).child pos)

def terms : Rows m → Nat
  | [] => 0
  | r::rs => r.length + terms rs

theorem layers_size (f : Fin n → Fin m) (v : Var m) (q : Form m) :
    (layers m n f v q).length = 2*n+2 ∧ terms (layers m n f v q) = 12*n+2*q.length+3 := by
  induction n generalizing v q with
  | zero => simp [layers,terms]; omega
  | succ n ih =>
    simp only [layers,List.length_cons,terms,List.length_nil,(ih ..).1,(ih ..).2]
    omega

theorem rows_size (m : Nat) : (rows m).length = 2*m+3 ∧ terms (rows m) = 12*m+7 := by
  simp only [rows,List.length_cons,terms,List.length_nil,(layers_size ..).1,(layers_size ..).2]
  exact ⟨trivial,by omega⟩

def Fits (q : Form m) := ∀ a ∈ q, a.1.natAbs ≤ 2^(m+m)

@[simp] theorem fits_cons {a : Int} {v : Var m} {q : Form m} :
    Fits ((a,v)::q) ↔ a.natAbs ≤ 2^(m+m) ∧ Fits q := by simp [Fits]

@[simp] theorem fits_nil : Fits ([] : Form m) := by simp [Fits]

theorem layers_bound (f : Fin n → Fin m) (v : Var m) (q : Form m) (le : n ≤ m)
    (fit : Fits q) : ∀ r ∈ layers m n f v q, Fits r := by
  induction n generalizing v q with
  | zero => simp [layers, fit, Int.natAbs_neg, Nat.one_le_two_pow]
  | succ n ih =>
    have small : 2^n ≤ (2 : Nat)^(m+m) := Nat.pow_le_pow_right (by decide) (by omega)
    have sq : (2 : Nat)^n * 2^n ≤ 2^(m+m) := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    simp only [layers, List.forall_mem_cons]
    refine ⟨?_,?_,ih _ _ _ (by omega) ?_⟩ <;>
      simp [fit, Int.natAbs_neg, Int.natAbs_mul, Nat.one_le_two_pow, small, sq]

theorem rows_bound (m : Nat) : ∀ r ∈ rows m, Fits r := by
  have small : (2 : Nat)^m ≤ 2^(m+m) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [rows, List.forall_mem_cons]
  refine ⟨?_,layers_bound _ _ _ (by omega) ?_⟩ <;>
    simp [Int.natAbs_neg, Nat.one_le_two_pow, small]

theorem rows_1024 :
    (rows 10).length = 23 ∧
    (∃ w, Holds (value 1 1024 1048576 w) (rows 10)) ∧
    ¬ (∃ w, Holds (value 1 1024 1048575 w) (rows 10)) := by
  refine ⟨(rows_size 10).1, ?_, ?_⟩
  · rw [rows_project]; exact capped_covers _
  · rw [rows_project]; exact no_bad_caller (capped_typing _) 1024

end JCA.Arithmetic
