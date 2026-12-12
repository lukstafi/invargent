import JCA.DAG.Meter

namespace JCA.LowerRun
open DAG

/-- Descending order allows a single traversal without lifting
    previously allocated indices at each step. -/
def descend (n : Nat) : (k : Nat) → k ≤ n → List (Fin n)
  | 0, _ => []
  | k+1, h => ⟨k,h⟩ :: descend n k (Nat.le_of_succ_le h)

def indices (n : Nat) := descend n n (Nat.le_refl _)

@[simp] theorem indices_length (n : Nat) : (indices n).length = n := by
  suffices ∀ k h, (descend n k h).length = k from this n _
  intro k
  induction k <;> simp_all [descend]

theorem covered {n} (i : Fin n) : i ∈ indices n := by
  suffices ∀ k h, i.val < k → i ∈ descend n k h from this n _ i.isLt
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro h lt
    rw [descend]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | less
    · exact List.mem_cons.mpr (.inl (Fin.ext eq))
    · exact .tail _ (ih _ less)

namespace Meter
variable {α β : Type} {d : Nat}

/-- Add a fixed charge for one bounded operation on a computed value.
    Its specification stays suspended under the work index. -/
@[inline] def step {a : Unit → α} (r : Work a d) (f : α → β) (k : Nat) :
    Run (f (a ())) (d+k) :=
  ⟨f r.result,r.ticks+k,congrArg f r.correct,Nat.add_le_add_right r.bound _⟩

/-- Each step takes a branch and increments the length. -/
def length : (xs : List α) → Run xs.length (2 * xs.length + 1)
  | [] => Run.unit 0
  | _ :: xs =>
    (step (length xs) (· + 1) 2).weaken (by rw [List.length_cons]; omega)

/-- List map with a uniform bound for each call of the supplied body. -/
def map {f : α → β} (body : ∀ x, Run (f x) d) :
    (xs : List α) → Run (xs.map f) (xs.length * (d + 2) + 1)
  | [] => (Run.unit []).weaken (by simp)
  | x :: xs =>
    (step ((body x).both (map body xs) List.cons) id 1).weaken
      (by rw [List.length_cons,Nat.succ_mul]; omega)

/-- Reading a list and laying out an array. The fee includes a length
    pass and a second pass allocating and copying the cells. Inline
    the pair so Lean 4.19 reuses the array when projecting both fields. -/
@[inline] def array (xs : List α) : Run xs.toArray (5 * xs.length + 2) :=
  let size := length xs
  ⟨xs.toArray,size.ticks + 3 * size.result + 1,rfl,
    by have := size.bound; rw [size.correct]; omega⟩

def down (n : Nat) : (k : Nat) → (h : k ≤ n) → Run (descend n k h) (3*k+1)
  | 0, _ => Run.unit []
  | k+1, h =>
    (step (down n k (Nat.le_of_succ_le h)) ((⟨k,h⟩ : Fin n) :: ·) 3).weaken (by omega)

def range (n : Nat) : Run (indices n) (3*n+1) := down n n (Nat.le_refl _)

end Meter
end JCA.LowerRun
