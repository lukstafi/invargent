import JCA.Designated.Packing
import JCA.Designated.Core
import JCA.Designated.Substitution

namespace JCA.Designated.Forbidden
open Pattern Certificate Branching

inductive Coord (d p : Nat) where
  | g | k | port (i : Fin p) | tag | data (i : Fin d) | out
  deriving DecidableEq

abbrev size (d p : Nat) := p + d + 4
abbrev Name (d p : Nat) := Fin (size d p)

variable {d p : Nat}

def pos : Coord d p → Name d p
  | .g => ⟨0,by unfold size; omega⟩
  | .k => ⟨1,by unfold size; omega⟩
  | .port i => ⟨2+i.val,by unfold size; omega⟩
  | .tag => ⟨2+p,by unfold size; omega⟩
  | .data i => ⟨3+p+i.val,by unfold size; omega⟩
  | .out => ⟨3+p+d,by unfold size; omega⟩

def coord (x : Name d p) : Coord d p :=
  if _ : x.val = 0 then .g else if _ : x.val = 1 then .k else
  if h : x.val < 2+p then .port ⟨x.val-2,by omega⟩ else
  if _ : x.val = 2+p then .tag else
  if h : x.val < 3+p+d then .data ⟨x.val-(3+p),by omega⟩ else .out

@[simp] theorem coord_pos (c : Coord d p) : coord (pos c) = c := by
  cases c <;> simp only [coord,pos] <;> repeat' first | contradiction | split | rfl | omega | (congr 1; apply Fin.ext; simp; omega)

@[simp] theorem pos_coord (x : Name d p) : pos (coord x) = x := by
  apply Fin.ext
  have h := x.isLt
  unfold size at h
  unfold coord
  repeat' first | split | (simp only [pos]; omega)

@[simp] theorem pos_eq {x y : Coord d p} : pos x = pos y ↔ x = y :=
  ⟨fun h => by simpa only [coord_pos] using congrArg coord h,congrArg pos⟩

theorem by_coord {M : Name d p → Prop} (x : Name d p) (h : ∀ c, M (pos c)) : M x := by
  rw [← pos_coord x]; exact h _

abbrev T (d p : Nat) : Mask (size d p) := fun i => 1 ≤ i.val ∧ i.val < 2+p

/-- The key and ports join the universal block in `Q_refl` (`rigid = true`).
    In `Q_strict` (`rigid = false`) they join the initial existential block. -/
abbrev U (d p : Nat) (rigid : Bool) : Mask (size d p) :=
  fun i => (if rigid then 1 else 2+p) ≤ i.val ∧ i.val < 3+p+d

/-- Use reflexive comparison for `Q_refl` (`true`) and strict comparison for `Q_strict` (`false`). -/
def comparison (d p : Nat) (rigid : Bool) :=
  if rigid then reflexive (U d p rigid) else strict (U d p rigid)

def read (d p : Nat) : Comparison (size d p) :=
  fun i j => ¬ (i = pos (.k : Coord d p) ∧ j = pos (.tag : Coord d p))

theorem order_ok (rigid : Bool) (x y) (hx : U d p rigid x) (hy : T d p y) :
    comparison d p rigid x y := by
  cases rigid
  · simp only [U,Bool.false_eq_true,if_false] at hx
    exact ⟨show y.val < x.val by unfold T at hy; omega,x,
      show y.val < x.val by unfold T at hy; omega, Nat.le_refl _,
      fun same => Nat.not_le_of_lt hy.2 (same.mpr hx).1⟩
  · rintro ⟨_,z,lt,le,ne⟩
    exact ne ⟨fun _ => ⟨Nat.le_trans hy.1 (Nat.le_of_lt lt),Nat.lt_of_le_of_lt le hx.2⟩,
      fun _ => ⟨hy.1,by have := hy.2; omega⟩⟩

variable {S I : Type} {r : S → Nat}

structure Questions (r : S → Nat) (d p : Nat) (I : Type) where
  rows : List I
  all : ∀ i, i ∈ rows
  L : Fin p → Pattern r (Fin d)
  left : I → Pattern r (Fin d)
  right : I → Pattern r (Fin d)

def atRow {A B : Type} (b : A → Pattern r B) (x : B → Tree r) := fun i => (b i).eval x

variable (P : Padding r) (F : Questions r d p I)

def Observed :=
  ∃ (x : Fin d → Tree r) (w : Fin p → Tree r), ∀ i,
    ∃ b q : Pattern r (Fin p),
      b.eval (atRow F.L x) = (F.left i).eval x ∧
      q.eval (atRow F.L x) = (F.right i).eval x ∧ b.eval w = q.eval w

def data (i : Fin d) : Pattern r (Name d p) := hole (pos (.data i))
def port (i : Fin p) : Pattern r (Name d p) := hole (pos (.port i))

def premise : System r (size d p) :=
  [⟨hole (pos .g),bundle P ((names d).map data) ((names p).map fun i => (F.L i).sub data)
    (F.rows.map fun j => (F.left j).sub data) (F.rows.map fun j => (F.right j).sub data)⟩]

def conclusion : System r (size d p) :=
  ⟨hole (pos .out),wrap P (hole (pos .tag)) (F.rows.map fun j => (F.left j).sub data)⟩ ::
  ⟨hole (pos .k),wrap P (hole (pos .tag)) (F.rows.map fun j => (F.right j).sub data)⟩ ::
  (names p).map fun i => ⟨port i,(F.L i).sub data⟩

def xs (t : Name d p → Tree r) := fun i => t (pos (.data i))
def ns (t : Name d p → Tree r) := fun i => t (pos (.port i))

def J (x : Fin d → Tree r) (l : Fin p → Tree r) :=
  guard P ((names d).map x) ((names p).map l)
    (F.rows.map (atRow F.left x)) (F.rows.map (atRow F.right x))

theorem pre (t : Name d p → Tree r) :
    Holds (premise P F) t ↔ t (pos .g) = J P F (xs t) (atRow F.L (xs t)) := by
  simp [Holds,premise,eval,eval_sub,data,J,atRow,xs,Function.comp_def]
  rfl

theorem post (t : Name d p → Tree r) :
    Holds (conclusion P F) t ↔
      t (pos .out) = pack P (t (pos .tag)) (F.rows.map (atRow F.left (xs t))) ∧
      t (pos .k) = pack P (t (pos .tag)) (F.rows.map (atRow F.right (xs t))) ∧
      ns t = atRow F.L (xs t) := by
  simp [Holds,conclusion,eval,eval_sub,data,port,atRow,xs,ns,Function.comp_def,funext_iff]
  rfl

/-- Recover syntactic support from the dependence of the evaluation. -/
theorem support {A : Type} [DecidableEq A] (base : Alphabet r) {y : A} {b : Pattern r A}
    (occ : occurs y b) (indep : ∀ t v, (∀ z, z ≠ y → t z = v z) → b.eval t = b.eval v) : False := by
  obtain ⟨x,z,ne⟩ := Maximal.different base
  have h := Pattern.recover occ (indep (fun _ => x) (fun i => if i = y then z else x)
    (fun _ n => (if_neg n).symm))
  exact ne (by simpa using h)

theorem inside {W : Mask (size d p)}
    (hx : ∀ i, W (pos (.data i))) :
    InputOnly (Ports.Independent W (T d p) (pos .tag)) (premise P F) := by
  intro e m y o
  cases List.mem_singleton.mp m
  rcases o with h|h
  · cases (show y = pos (.g : Coord d p) from h)
    simp [Ports.Independent,T,pos,Fin.lt_def]
  · by_cases hit : ∃ i, y = pos (.data i : Coord d p)
    · obtain ⟨i,rfl⟩ := hit
      exact ⟨by simp [T,pos]; omega,by simp,.inl (hx i)⟩
    exfalso
    apply support P.alphabet h
    intro t v same
    have eq : xs t = xs v := funext fun i => same _ (fun e => hit ⟨i,e.symm⟩)
    simp only [data,eval_bundle,List.map_map,Function.comp_def,eval_sub,eval]
    unfold xs at eq
    rw [eq]

end JCA.Designated.Forbidden
