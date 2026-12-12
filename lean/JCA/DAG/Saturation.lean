import Std

namespace JCA.DAG

/-- A concrete enumeration including every index. Repetitions are harmless
    and count towards the running bounds. -/
structure Space (I : Type) where
  list : List I
  complete : ∀ i, i ∈ list

namespace Space
variable {I J : Type}

def fin (n : Nat) : Space (Fin n) :=
  ⟨List.ofFn id,fun i => List.mem_ofFn.mpr ⟨i,rfl⟩⟩

def union (u : Space I) (v : Space J) : Space (Sum I J) where
  list := u.list.map Sum.inl ++ v.list.map Sum.inr
  complete i := by
    cases i <;> simp [u.complete,v.complete]

def pairs (u : Space I) : Space (I × I) where
  list := u.list.flatMap fun i => u.list.map (i,·)
  complete
    | (i,j) => List.mem_flatMap.mpr ⟨i,u.complete i,List.mem_map.mpr ⟨j,u.complete j,rfl⟩⟩

@[simp] theorem fin_length (n : Nat) : (fin n).list.length = n := by simp [fin]

@[simp] theorem union_length (u : Space I) (v : Space J) :
    (u.union v).list.length = u.list.length + v.list.length := by simp [union]

@[simp] theorem pairs_length (u : Space I) : u.pairs.list.length = u.list.length ^ 2 := by
  have len (xs : List I) :
      (xs.flatMap fun i => u.list.map (i,·)).length = xs.length * u.list.length := by
    induction xs <;> simp_all [Nat.succ_mul,Nat.add_comm]
  rw [pairs]; exact (len _).trans (Nat.pow_two _).symm

variable [DecidableEq I] (u : Space I) (fire : List I → I → Bool)

/-- Fire all justified facts against the preceding table. A round scans
    the fixed universe and retains all previous entries. -/
def step (old : List I) : List I :=
  u.list.filter fun i => decide (i ∈ old) || fire old i

@[simp] theorem mem_step (xs : List I) (i : I) :
    i ∈ u.step fire xs ↔ i ∈ xs ∨ fire xs i := by simp [step,u.complete]

def iterate : Nat → List I
  | 0 => []
  | k+1 => step u fire (iterate k)

omit [DecidableEq I] in
private theorem growFilter {a b : I → Bool} (xs : List I)
    (h : ∀ i ∈ xs, a i → b i) : (xs.filter a).Sublist (xs.filter b) := by
  induction xs with
  | nil => exact .slnil
  | cons i xs ih =>
    have tail := ih fun j m => h j (.tail _ m)
    rw [List.filter_cons,List.filter_cons]
    split
    · rename_i hi
      rw [if_pos (h _ (.head _) hi)]
      exact tail.cons₂ _
    · split
      · exact tail.cons _
      · exact tail

theorem increasing (k : Nat) : (u.iterate fire k).Sublist (u.iterate fire (k+1)) := by
  cases k with
  | zero => exact List.nil_sublist _
  | succ k =>
    apply growFilter
    intro i m ok
    have old : i ∈ u.iterate fire (k+1) := List.mem_filter.mpr ⟨m,ok⟩
    exact (Bool.or_eq_true ..).mpr (.inl (decide_eq_true old))

theorem growth (k : Nat) (diff : u.iterate fire (k+1) ≠ u.iterate fire k) :
    k < (u.iterate fire (k+1)).length := by
  have inc : (u.iterate fire k).length < (u.iterate fire (k+1)).length :=
    Nat.lt_of_not_ge fun h => diff ((u.increasing fire k).eq_of_length_le h).symm
  induction k with
  | zero => omega
  | succ k ih =>
    have ne : u.iterate fire (k+1) ≠ u.iterate fire k := fun eq =>
      diff (congrArg (u.step fire) eq)
    have prev := ih ne (Nat.lt_of_not_ge fun h =>
      ne ((u.increasing fire k).eq_of_length_le h).symm)
    omega

theorem stationary : u.step fire (u.iterate fire u.list.length) = u.iterate fire u.list.length := by
  apply Classical.byContradiction
  intro ne
  have h := u.growth fire u.list.length ne
  exact Nat.not_lt_of_ge (List.length_filter_le _ _) h

/-- An early exit avoids rescanning a table that has already stabilized. -/
def loop : Nat → List I → List I
  | 0, xs => xs
  | k+1, xs =>
    let ys := u.step fire xs
    if ys = xs then xs else loop k ys

def close := u.loop fire u.list.length []

theorem loop_eq (k : Nat) (xs : List I) :
    u.loop fire (k+1) xs = u.loop fire k (u.step fire xs) := by
  rw [loop]
  by_cases e : u.step fire xs = xs
  · simp only [e,if_true]
    cases k <;> simp [loop,e]
  · simp [e]

theorem close_eq : u.close fire = u.iterate fire u.list.length := by
  have help (k l : Nat) :
      u.loop fire k (u.iterate fire l) = u.iterate fire (l+k) := by
    induction k generalizing l with
    | zero => rfl
    | succ k ih => rw [loop_eq,Nat.add_succ,← Nat.succ_add]; exact ih (l+1)
  simpa only [Nat.zero_add] using help u.list.length 0

theorem insert {i : I} (h : fire (u.close fire) i) : i ∈ u.close fire := by
  have fixed : u.step fire (u.close fire) = u.close fire := by rw [close_eq,stationary]
  exact fixed ▸ (u.mem_step fire (u.close fire) i).mpr (.inr h)

theorem invariant (P : I → Prop)
    (h : ∀ xs, (∀ i ∈ xs, P i) → ∀ i, fire xs i → P i) :
    ∀ i ∈ u.close fire, P i := by
  rw [close_eq]
  generalize u.list.length = n
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    intro i m
    exact ((u.mem_step ..).mp m).elim (ih i) (h _ ih i)

end Space
end JCA.DAG
