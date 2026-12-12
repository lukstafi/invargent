import JCA.Arithmetic.Orbit

namespace JCA.Arithmetic

variable {N c j m : Nat} {d z x u : Int}

theorem advance_right (c j : Nat) (d z x : Int) :
    advance d (z-c*d) (advance d z x c) j = advance d z x (c+j) := by
  simp only [advance, Int.natCast_add, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

theorem advance_left (le : j ≤ c) (d z x : Int) :
    advance d (c*d-z) (advance d z x c) j = advance d z x (c-j) := by
  simp only [advance, Int.ofNat_sub le, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

theorem Horizon.lower (h : Horizon N d u x) (le : z ≤ u) : Horizon N d z x := by
  intro k lk
  have := h k lk
  have := Int.mul_le_mul_of_nonneg_left le (show 0 ≤ (k : Int) by omega)
  unfold advance at *
  omega

def foldAt (c : Nat) (d z : Int) := max (z-c*d) (c*d-z)

theorem foldAt_bounds (c : Nat) (d z : Int) :
    z-c*d ≤ foldAt c d z ∧ c*d-z ≤ foldAt c d z := by
  unfold foldAt
  omega

theorem Horizon.fold (h : Horizon (c*2) d z x) :
    Horizon c d (foldAt c d z) (advance d z x c) := by
  intro j le
  rw [foldAt, Int.max_def]
  split
  · rw [advance_left le]
    exact h _ (by omega)
  · rw [advance_right]
    exact h _ (by omega)

/-- The upper bound u need not be tight. Each half of the original
    interval follows by monotonicity from the same smaller horizon. -/
theorem Horizon.unfoldAt (h : Horizon c d u (advance d z x c))
    (lo : z-c*d ≤ u) (hi : c*d-z ≤ u) : Horizon (c*2) d z x := by
  intro k le
  by_cases left : k ≤ c
  · have a := h.lower hi (c-k) (by omega)
    rw [advance_left (by omega), Nat.sub_sub_self left] at a
    exact a
  · have a := h.lower lo (k-c) (by omega)
    rw [advance_right, Nat.add_sub_of_le (by omega)] at a
    exact a

abbrev Witness (m : Nat) := Fin m → Int

def Fold : (m : Nat) → Int → Int → Int → Witness m → Prop
  | 0, d, z, x, _ => 0 ≤ x ∧ z + z ≤ x + d
  | m+1, d, z, x, w =>
    let c := (2^m : Nat)
    z-c*d ≤ w 0 ∧ c*d-z ≤ w 0 ∧
    Fold m d (w 0) (advance d z x c) (fun i => w i.succ)

def tight : (m : Nat) → Int → Int → Witness m
  | 0, _, _ => Fin.elim0
  | m+1, d, z =>
    let u := foldAt (2^m) d z
    Fin.cases u (tight m d u)

theorem base_iff (d z x : Int) : (0 ≤ x ∧ z + z ≤ x + d) ↔ Horizon 1 d z x := by
  have eq : advance d z x 1 = x-z-z+d := by simp [advance]
  constructor
  · intro h k le
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · simpa using h.1
    · rw [eq]; omega
  · intro h
    have a := h 0 (by decide)
    have b := h 1 (by decide)
    rw [advance_zero] at a
    rw [eq] at b
    omega

theorem Fold.sound {w : Witness m} (h : Fold m d z x w) : Horizon (2^m) d z x := by
  induction m generalizing z x with
  | zero => exact (base_iff d z x).mp h
  | succ m ih =>
    rw [Nat.pow_succ]
    rw [Fold] at h
    exact (ih h.2.2).unfoldAt h.1 h.2.1

theorem Fold.complete (h : Horizon (2^m) d z x) : Fold m d z x (tight m d z) := by
  induction m generalizing z x with
  | zero => exact (base_iff d z x).mpr h
  | succ m ih =>
    rw [Nat.pow_succ] at h
    simp only [Fold,tight,Fin.cases_zero,Fin.cases_succ]
    exact ⟨(foldAt_bounds ..).1,(foldAt_bounds ..).2,ih h.fold⟩

def Opened (m : Nat) (d z x : Int) (w : Witness m) :=
  z ≤ ((2^m : Nat) : Int)*d ∧ Fold m d z x w

theorem Opened.sound {w : Witness m} (h : Opened m d z x w) : Capped (2^m) d z x :=
  ⟨h.1,Fold.sound h.2⟩

theorem Opened.complete (h : Capped (2^m) d z x) : Opened m d z x (tight m d z) :=
  ⟨h.1, Fold.complete h.2⟩

theorem projection (m : Nat) (d z x : Int) :
    (∃ w, Opened m d z x w) ↔ Capped (2^m) d z x :=
  ⟨fun ⟨_,w⟩ => w.sound,fun h => ⟨_,Opened.complete h⟩⟩

theorem Opened.guard {w : Witness m} (h : Opened m d z x w) (pos : 0 < d) : 0 ≤ x :=
  (capped_typing _).guard pos h.sound

/-- The new witness depends on the child's public coordinates alone.
    Every feasible parent opening, including a loose one, suffices. -/
theorem Opened.child {w : Witness m} (h : Opened m d z x w) (pos : 0 < d) :
    Opened m d (z-d) (x-z-z+d) (tight m d (z-d)) :=
  Opened.complete ((capped_typing _).child pos h.sound)

theorem Opened.caller (m : Nat) :
    let n := ((2^m : Nat) : Int)
    Opened m 1 n (n*n) (tight m 1 n) :=
  Opened.complete (capped_covers _)

theorem Opened.reject (m : Nat) :
    let n := ((2^m : Nat) : Int)
    ∀ w, ¬ Opened m 1 n (n*n-1) w :=
  fun _ h => no_bad_caller (capped_typing _) _ h.sound

end JCA.Arithmetic
