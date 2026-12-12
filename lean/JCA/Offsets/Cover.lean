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

/-- Every translated mark in one group occurs either at one of n
    auxiliary values, or in a translate of one of the n output groups.
    Two ports therefore agree on the same source of coverage. -/
theorem cover (i : Fin n) (v : Int) (Z Y : Fin n → Int)
    (all : ∀ j, (∃ x, v + tag i j = Z x) ∨
      ∃ x u, v + tag i j = Y x + tag x u) :
    v = Y i := by
  have may (j) : ∃ c : Bool × Fin n,
      if c.1 then ∃ u, v + tag i j = Y c.2 + tag c.2 u else v + tag i j = Z c.2 := by
    rcases all j with ⟨x,h⟩ | ⟨x,u,h⟩
    · exact ⟨(false,x),h⟩
    · exact ⟨(true,x),u,h⟩
  obtain ⟨f,ok⟩ := Classical.skolem.mp may
  obtain ⟨a,b,diff,eq⟩ := repeat_colour f
  have r := ok a
  have t := ok b
  rw [eq] at r
  have ne : index i a ≠ index i b := fun e => diff (separate e).2
  cases h : f b with
  | mk on x =>
    cases on <;> simp only [h,Bool.false_eq_true,if_false,if_true] at r t
    · unfold tag at r t
      exact (ne (inj (within i a) (within i b) (by omega))).elim
    · obtain ⟨u,left⟩ := r
      obtain ⟨w,right⟩ := t
      unfold tag at left right
      have aligned := sidon (within i a) (within i b) (within x u) (within x w) ne (by omega)
      rw [aligned.1] at left
      rw [(separate aligned.1).1]
      omega

end JCA.Offsets
