import JCA.Thesis.Matching

namespace JCA.Thesis.Tuples

variable {X Y S : Type} {rank : S → Nat}

section Counting
variable [DecidableEq X]

def distinct : List X → List X
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

@[simp] theorem mem_distinct {x : X} {xs : List X} :
    x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons y ys ih =>
    rw [distinct]
    split
    · rename_i hy
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ hy) id⟩
    · simp [ih]

theorem nodup_distinct (xs : List X) : (distinct xs).Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons y ys ih =>
    rw [distinct]
    split <;> simp_all

theorem distinct_sublist (xs : List X) : (distinct xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons y ys ih =>
    rw [distinct]
    split
    · exact .cons y ih
    · exact .cons₂ y ih

theorem length_bound {xs ys : List X} (nd : xs.Nodup) (incl : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨miss,h⟩ := List.nodup_cons.mp nd
    have mem := incl x (by simp)
    have small : xs.length ≤ (ys.erase x).length := by
      apply ih h
      intro y hy
      have ne : y ≠ x := by rintro rfl; exact miss hy
      exact (List.mem_erase_of_ne ne).mpr (incl y (by simp [hy]))
    have pos := List.length_pos_of_mem mem
    rw [List.length_erase_of_mem mem] at small
    rw [List.length_cons]
    omega

theorem injective_at_bound [DecidableEq Y] {xs : List X} {ys : List Y} {f : X → Y}
    (nd : ys.Nodup) (incl : ∀ y ∈ ys, ∃ x ∈ xs, f x = y) (cap : xs.length ≤ ys.length)
    {x z : X} (hx : x ∈ xs) (hz : z ∈ xs) (eq : f x = f z) : x = z := by
  by_cases same : x = z
  · exact same
  have short : ys.length ≤ ((xs.erase x).map f).length := by
    apply length_bound nd
    intro y mem
    obtain ⟨u,hu,rfl⟩ := incl y mem
    apply List.mem_map.mpr
    by_cases hit : u = x
    · subst u
      exact ⟨z,(List.mem_erase_of_ne (Ne.symm same)).mpr hz,eq.symm⟩
    · exact ⟨u,(List.mem_erase_of_ne hit).mpr hu,rfl⟩
  have pos := List.length_pos_of_mem hx
  rw [List.length_map,List.length_erase_of_mem hx] at short
  omega

end Counting

def sum (xs : List X) (f : X → Nat) := (xs.map f).sum

@[simp] theorem sum_nil (f : X → Nat) : sum [] f = 0 := rfl

@[simp] theorem sum_cons (x : X) (xs : List X) (f : X → Nat) :
    sum (x::xs) f = f x + sum xs f := by simp [sum]

theorem sum_append (xs ys : List X) (f : X → Nat) :
    sum (xs ++ ys) f = sum xs f + sum ys f := by
  induction xs <;> simp_all [Nat.add_assoc]

theorem sublist_sum {xs ys : List X} (sub : xs.Sublist ys) (f : X → Nat) :
    sum xs f ≤ sum ys f := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [sum_cons]; omega
  | cons₂ _ _ ih => rw [sum_cons,sum_cons]; omega

theorem ofFn_map {n : Nat} (f : Fin n → X) (g : X → Y) :
    (List.ofFn f).map g = List.ofFn (fun i => g (f i)) := by
  induction n <;> simp_all [List.ofFn_succ]

/-- Count all occurrences in the expanded tree, including each copy
    of a shared parameter. -/
def size : Pattern rank X → Nat
  | .hole _ => 1
  | .node _ args => (List.ofFn fun i => size (args i)).sum + 1

theorem size_pos (p : Pattern rank X) : 0 < size p := by
  cases p <;> simp [size]

private theorem vars_le_aux {n : Nat} {args : Fin n → Pattern rank X}
    (h : ∀ i, (args i).vars.length ≤ size (args i)) :
    (List.ofFn fun i => (args i).vars).flatten.length ≤
      (List.ofFn fun i => size (args i)).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have tail := ih (args := fun i => args i.succ) (fun i => h i.succ)
    simp only [List.ofFn_succ,List.flatten_cons,List.length_append,List.sum_cons]
    exact Nat.add_le_add (h 0) tail

theorem vars_le (p : Pattern rank X) : p.vars.length ≤ size p := by
  induction p with
  | hole => exact Nat.le_refl _
  | node _ _ ih => exact Nat.le_succ_of_le (vars_le_aux ih)

theorem hole_at_bound {p : Pattern rank X} (eq : size p ≤ p.vars.length) :
    ∃ x, p = .hole x := by
  cases p with
  | hole => exact ⟨_,rfl⟩
  | node g args =>
    have bound := vars_le_aux (fun i => vars_le (args i))
    rw [size,Pattern.vars] at eq
    omega

def cost (σ : X → Pattern rank Y) (x : X) := size (σ x) - 1

private theorem sub_size_aux {n : Nat} (σ : X → Pattern rank Y)
    {args : Fin n → Pattern rank X}
    (h : ∀ i, size ((args i).sub σ) = size (args i) + sum (args i).vars (cost σ)) :
    (List.ofFn fun i => size ((args i).sub σ)).sum =
      (List.ofFn fun i => size (args i)).sum +
      sum (List.ofFn fun i => (args i).vars).flatten (cost σ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have tail := ih (args := fun i => args i.succ) (fun i => h i.succ)
    simp only [List.ofFn_succ,List.flatten_cons,List.sum_cons,sum_append,tail,h 0]
    omega

theorem size_sub (σ : X → Pattern rank Y) (p : Pattern rank X) :
    size (p.sub σ) = size p + sum p.vars (cost σ) := by
  induction p with
  | hole x =>
    have pos := size_pos (σ x)
    simp only [Pattern.sub,size,Pattern.vars,sum_cons,sum_nil,cost]
    omega
  | node g args ih =>
    have h := sub_size_aux σ ih
    rw [Pattern.sub,size,size,Pattern.vars]
    omega

theorem budget (σ : X → Pattern rank Y) (xs : List X) :
    (xs.flatMap fun x => (σ x).vars).length ≤ xs.length + sum xs (cost σ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,sum_cons,cost]
    have := vars_le (σ x)
    omega

theorem budget_tight (σ : X → Pattern rank Y) {xs : List X}
    (tight : xs.length + sum xs (cost σ) ≤ (xs.flatMap fun x => (σ x).vars).length) :
    ∀ x ∈ xs, ∃ y, σ x = .hole y := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := vars_le (σ x)
    have pos := size_pos (σ x)
    have tail := budget σ xs
    rw [List.flatMap_cons,List.length_append,List.length_cons,sum_cons,cost] at tight
    intro y mem
    rcases List.mem_cons.mp mem with rfl | hy
    · exact hole_at_bound (by omega)
    · exact ih (by omega) y hy

end JCA.Thesis.Tuples
