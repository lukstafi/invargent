import JCA.Offsets.Cover

namespace JCA.OffsetRun.Coverage
open Offsets
variable {n m : Nat}

/-- A slot stands for one auxiliary value or one translated group. -/
abbrev Slot (n : Nat) := Bool × Fin n

def slot (j : Fin (2*n)) : Slot n :=
  if h : j.val < n then (false,⟨j.val,h⟩) else (true,⟨j.val-n,by omega⟩)

theorem slot_inj {j k : Fin (2*n)} (eq : slot j = slot k) : j = k := by
  unfold slot at eq
  split at eq <;> split at eq <;> simp at eq <;> omega

/-- Omit b from the ordered list of ports. -/
def skip (b j : Port n) (ne : j ≠ b) : Fin (2*n) :=
  ⟨if j.val < b.val then j.val else j.val-1,by
    have lt : j.val < 2*n+1 := j.isLt
    have m : b.val < 2*n+1 := b.isLt
    have unequal : j.val ≠ b.val := fun e => ne (Fin.ext e)
    split <;> omega⟩

theorem skip_inj (b j k : Port n) (a : j ≠ b) (c : k ≠ b)
    (eq : skip b j a = skip b k c) : j = k := by
  have same := congrArg Fin.val eq
  simp only [skip] at same
  have u : j.val ≠ b.val := fun e => a (Fin.ext e)
  have v : k.val ≠ b.val := fun e => c (Fin.ext e)
  apply Fin.ext
  split at same <;> split at same <;> omega

def swap (x y z : Slot n) := if z = x then y else if z = y then x else z

theorem swap_inj (x y : Slot n) {z t : Slot n} (h : swap x y z = swap x y t) : z = t := by
  have twice (a : Slot n) : swap x y (swap x y a) = a := by
    by_cases u : a = x
    · subst a; by_cases e : y = x <;> simp [swap,e]
    by_cases v : a = y
    · subst a; simp [swap,u]
    simp [swap,u,v]
  rw [← twice z,h,twice]

/-- Choose one collision in advance. Every other slot then receives
    at most one port. -/
theorem allocate (a b : Port n) (diff : a ≠ b) (p : Slot n) :
    ∃ f : Port n → Slot n, (∀ j, f j = p → j = a ∨ j = b) ∧
      ∀ j k, f j ≠ p → f j = f k → j = k := by
  let pivot := slot (skip b a diff)
  let g := fun j h => swap pivot p (slot (skip b j h))
  have hit (h : a ≠ b) : g a h = p := by simp [g,swap,pivot]
  have inj (i j) (u : i ≠ b) (v : j ≠ b) (h : g i u = g j v) : i = j :=
    skip_inj b i j u v (slot_inj (swap_inj pivot p h))
  let f (j : Port n) := if h : j = b then p else g j h
  refine ⟨f,?_,?_⟩
  · intro j eq
    unfold f at eq
    split at eq
    · exact .inr (by assumption)
    · exact .inl (inj j a _ diff (eq.trans (hit diff).symm))
  · intro i j miss eq
    have other : f j ≠ p := eq ▸ miss
    unfold f at miss other eq
    split at eq
    · rename_i h
      simp [h] at miss
    · split at eq
      · rename_i h
        simp [h] at other
      · exact inj i j _ _ eq

end JCA.OffsetRun.Coverage
