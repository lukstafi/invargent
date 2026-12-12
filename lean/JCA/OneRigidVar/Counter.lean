import JCA.OneRigidVar.Separation

/- An exponentially long witness over a single constant. A letter j
   names the bit set by an increment. All lower bits must be one and
   are cleared. A second attempt to set the same bit is illegal. -/
namespace JCA.OneRigidVar.Counter
open Chains TreeTest Marks

def step (i j : Nat) (q : Option Bool) : Option Bool :=
  if j < i then q
  else if q = some (decide (i < j)) then some (decide (j = i)) else none

def run (i : Nat) : List Nat → Option Bool
  | [] => some false
  | j :: w => step i j (run i w)

def Valid (n : Nat) (w : List Nat) := ∀ i : Fin n, run i.val w = some true

/-- Count increments that reach bit i. -/
def visits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: w => if j < i then visits i w else visits i w + 1

theorem visits_eq (i : Nat) (w : List Nat) {b : Bool} (ok : run i w = some b) :
    visits i w = 2 * visits (i+1) w + (if b then 1 else 0) := by
  induction w generalizing b with
  | nil =>
    simp [run] at ok
    subst b
    rfl
  | cons j w ih =>
    rw [run,step] at ok
    by_cases lt : j < i
    · rw [if_pos lt] at ok
      rw [visits,visits,if_pos lt,if_pos (by omega : j < i+1),ih ok]
    rw [if_neg lt] at ok
    split at ok
    · rename_i h
      obtain rfl := Option.some.inj ok
      rw [visits,if_neg lt,visits]
      have prev := ih h
      by_cases e : i < j
      · simp [e,Ne.symm (Nat.ne_of_lt e),show ¬ j < i+1 by omega] at prev ⊢
        omega
      · have : j = i := by omega
        subst j
        simp at prev ⊢
        omega
    · contradiction

theorem visits_zero (w : List Nat) : visits 0 w = w.length := by
  induction w <;> simp_all [visits]

theorem length_lower {n : Nat} {w : List Nat} (ok : Valid n w) : 2^n ≤ w.length+1 := by
  have bound (m i : Nat) (hi : i + m = n) : 2^m ≤ visits i w + 1 := by
    induction m generalizing i with
    | zero => simp
    | succ m ih =>
      have h := ih (i+1) (by omega)
      rw [Nat.pow_succ,visits_eq i w (ok ⟨i,by omega⟩)]
      simp only [if_true]
      omega
  simpa [visits_zero] using bound n 0 (by omega)

/-- The central increment at n resets all lower bits, so the two
    copies of the shorter word start with the same lower bits. -/
def word : Nat → List Nat
  | 0 => []
  | n+1 => word n ++ (n :: word n)

theorem reset {i : Nat} {w : List Nat} (h : run i w = some false) (v : List Nat) :
    run i (v ++ w) = run i v := by
  induction v with
  | nil => exact h
  | cons j v ih => rw [List.cons_append,run,run,ih]

theorem below {i : Nat} {v : List Nat} (h : ∀ j ∈ v, j < i) (w : List Nat) :
    run i (v ++ w) = run i w := by
  induction v with
  | nil => rfl
  | cons j v ih =>
    rw [List.cons_append,run,step,if_pos (h j (.head _)),ih (fun a m => h a (.tail _ m))]

theorem letters (n : Nat) : ∀ j ∈ word n, j < n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    intro j m
    simp only [word,List.mem_append,List.mem_cons] at m
    rcases m with h|rfl|h
    · exact Nat.lt_succ_of_lt (ih j h)
    · omega
    · exact Nat.lt_succ_of_lt (ih j h)

theorem valid (n : Nat) : Valid n (word n) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    rw [word]
    by_cases lt : i.val < n
    · have e : run i.val (word n) = some true := ih ⟨i.val,lt⟩
      have r : run i.val (n :: word n) = some false := by
        rw [run,step,e]
        simp [lt,show ¬n < i.val by omega,show n ≠ i.val by omega]
      rw [reset r,e]
    · have e : i.val = n := by omega
      have f : run n (word n) = some false := by simpa [run] using below (letters n) []
      rw [e,below (letters n),run,f]
      simp [step]

theorem length_word (n : Nat) : (word n).length + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word,List.length_append,List.length_cons,Nat.pow_succ]
    omega

end JCA.OneRigidVar.Counter
