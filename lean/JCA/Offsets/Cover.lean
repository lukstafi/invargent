import JCA.Offsets.Sidon
import JCA.Constants.Distinct
import JCA.Thesis.Budget

namespace JCA.Offsets
variable {n : Nat}

def count (n : Nat) := 2*n+1
abbrev Port (n : Nat) := Fin (count n)

def span (n : Nat) := n*count n
def index (i : Fin n) (j : Port n) := i.val * count n + j.val
def tag (i : Fin n) (j : Port n) := mark (span n) (index i j) + 1

theorem within (i : Fin n) (j : Port n) : index i j ≤ span n := by
  have := Nat.mul_le_mul_right (count n) i.isLt
  rw [Nat.succ_mul] at this
  unfold index span
  omega

theorem separate {i x : Fin n} {j u : Port n} (eq : index i j = index x u) :
    i = x ∧ j = u := by
  obtain ⟨a,b⟩ := split eq j.isLt u.isLt
  exact ⟨Fin.ext a,Fin.ext b⟩

theorem repeat_colour (f : Port n → Bool × Fin n) :
    ∃ a b, a ≠ b ∧ f a = f b := by
  apply Classical.byContradiction
  intro miss
  have nd := Constants.nodup_ofFn (f := f) (fun i j eq =>
    Classical.byContradiction fun ne => miss ⟨i,j,ne,eq⟩)
  let ys := List.ofFn (fun i : Fin n => (false,i)) ++ List.ofFn (fun i : Fin n => (true,i))
  have h : (List.ofFn f).length ≤ ys.length := by
    apply Thesis.Tuples.length_bound nd
    rintro ⟨b,x⟩ _
    simp [ys]
  simp only [ys,List.length_append,List.length_ofFn,count] at h
  omega

abbrev Labels (n : Nat) := Fin n → Port n → Nat

/-- Only differences inside one group have to identify their
    endpoints. An endpoint on its own need not identify the group. -/
structure Fresh (w : Labels n) : Prop where
  pos : ∀ i j, 0 < w i j
  single : ∀ i {a b}, w i a = w i b → a = b
  pair : ∀ {i x : Fin n} {a b u v : Port n}, a ≠ b →
    w i a + w x v = w i b + w x u → i = x ∧ a = u ∧ b = v

theorem fresh_tag (n : Nat) : Fresh (tag (n := n)) := by
  refine ⟨fun _ _ => Nat.succ_pos _,?_,?_⟩
  · intro i a b eq
    exact (separate (inj (within i a) (within i b) (Nat.add_right_cancel eq))).2
  · intro i x a b u v diff eq
    have ne : index i a ≠ index i b := fun e => diff (separate e).2
    unfold tag at eq
    have aligned := sidon (within i a) (within i b) (within x u) (within x v) ne (by omega)
    exact ⟨(separate aligned.1).1,(separate aligned.1).2,(separate aligned.2).2⟩

/-- Every translated mark in one group occurs either at one of n
    auxiliary values, or in a translate of one of the n output groups.
    Two ports therefore agree on the same source of coverage. -/
theorem Fresh.cover {w : Labels n} (fresh : Fresh w) (i : Fin n) (v : Int) (Z Y : Fin n → Int)
    (all : ∀ j, (∃ x, v + w i j = Z x) ∨
      ∃ x u, v + w i j = Y x + w x u) :
    v = Y i := by
  have may (j) : ∃ c : Bool × Fin n,
      if c.1 then ∃ u, v + w i j = Y c.2 + w c.2 u else v + w i j = Z c.2 := by
    rcases all j with ⟨x,h⟩ | ⟨x,u,h⟩
    · exact ⟨(false,x),h⟩
    · exact ⟨(true,x),u,h⟩
  obtain ⟨f,ok⟩ := Classical.skolem.mp may
  obtain ⟨a,b,diff,eq⟩ := repeat_colour f
  have r := ok a
  have t := ok b
  rw [eq] at r
  cases h : f b with
  | mk on x =>
    cases on <;> simp only [h,Bool.false_eq_true,if_false,if_true] at r t
    · exact (diff (fresh.single i (by omega))).elim
    · obtain ⟨u,left⟩ := r
      obtain ⟨d,right⟩ := t
      obtain ⟨rfl,rfl,rfl⟩ := fresh.pair (x := x) (i := i) (u := u) (v := d) diff (by omega)
      omega

theorem cover (i : Fin n) (v : Int) (Z Y : Fin n → Int)
    (all : ∀ j, (∃ x, v + tag i j = Z x) ∨
      ∃ x u, v + tag i j = Y x + tag x u) :
    v = Y i := (fresh_tag n).cover i v Z Y all

end JCA.Offsets
