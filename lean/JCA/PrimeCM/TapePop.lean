import JCA.PrimeCM.TapeRestore

namespace JCA.PrimeCM.Tape
open Turing

variable {Q A : Type} [DecidableEq A]
  (M : Machine Q A) (letters : Binary.Cover A)

/-- As each unit is read, the residue is held in control. Every full
    group contributes one unit to C. The equation relates the unread
    units and the current residue to the quotient still to collect. -/
theorem divide (q : Q) (left : Bool) (a t c : Nat)
    (i d : Value letters) (k : Nat)
    (small : i.val < letters.items.length+1) (digit_lt : d.val < letters.items.length+1)
    (eq : a+i.val = (letters.items.length+1)*k+d.val) :
    Steps M letters (pose left (.pop q left i) a t c)
      (pose left (.restore q (.inl left) d) 0 t (c+k)) := by
  induction a generalizing c i k with
  | zero =>
    have kz : k = 0 := by
      cases k with
      | zero => rfl
      | succ k => rw [Nat.mul_succ] at eq; omega
    subst k
    simp only [Nat.mul_zero,Nat.zero_add] at eq
    obtain rfl := Fin.ext eq
    exact .one (zero_step (z := count q left i) rfl)
  | succ a ih =>
    have step : (compile M letters).next (pose left (.pop q left i) (a+1) t c) =
        some (pose left (count q left i) a t c) :=
      dec_step (y := .restore q (.inl left) i) rfl
    refine .more step ?_
    unfold count
    split
    · rename_i lt
      exact ih c _ k lt (by simp only; omega)
    · rename_i full
      cases k with
      | zero => rw [Nat.mul_zero] at eq; omega
      | succ k =>
        rw [Nat.mul_succ] at eq
        have h := ih (c+1) 0 k (by simp) (by simp; omega)
        rw [show c+1+k = c+k.succ by omega] at h
        exact .more rfl h

theorem symbol_digit (a : A) : symbol M letters (digit letters a) = a := by
  have eq := letters.get_position a
  change letters.items[letters.number a]'(letters.number_lt a) = a at eq
  simp [symbol,digit,List.getElem?_eq_getElem (letters.number_lt a),eq]

theorem pop_number (q : Q) (left : Bool) (k t : Nat) (d : Value letters)
    (small : d.val < letters.items.length+1) :
    Steps M letters
      (pose left (.pop q left 0) ((letters.items.length+1)*k+d.val) t 0)
      (pose left (dispatch M letters q left (symbol M letters d)) k t 0) := by
  have start := divide M letters q left ((letters.items.length+1)*k+d.val) t 0 0 d k
    (by simp) small rfl
  have drain := restore M letters q (.inl left) d 0 t k
  rw [Nat.zero_add] at start drain
  exact start.trans drain

theorem pop (q : Q) (left : Bool) (xs : List A) (t : Nat) :
    Steps M letters (pose left (.pop q left 0) ((codec letters).pack xs) t 0)
      (pose left (dispatch M letters q left (Window.top M.blank xs))
        ((codec letters).pack xs.tail) t 0) := by
  cases xs with
  | nil => exact pop_number M letters q left 0 t 0 (by simp)
  | cons a xs =>
    have h := pop_number M letters q left ((codec letters).pack xs) t (digit letters a)
      (Nat.succ_lt_succ (letters.number_lt a))
    rw [symbol_digit] at h
    exact h

end JCA.PrimeCM.Tape
