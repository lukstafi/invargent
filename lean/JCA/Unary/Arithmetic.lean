import Std

namespace JCA.Unary.Binary

abbrev Stream := Nat → Bool

def bit (b : Bool) : Nat := if b then 1 else 0

def rest (x : Stream) : Stream := fun i => x (i+1)

/-- Little-endian inputs. Arithmetic uses a finite low segment. -/
def number : Nat → Stream → Nat
  | 0, _ => 0
  | W+1, x => bit (x 0) + 2 * number W (rest x)

def digits (n : Nat) : Stream
  | 0 => decide (n % 2 = 1)
  | i+1 => digits (n / 2) i

theorem number_digits {n W : Nat} (h : n < 2 ^ W) : number W (digits n) = n := by
  induction W generalizing n with
  | zero => by_cases hn : n = 0 <;> simp_all [number]
  | succ W ih =>
    have lo : n / 2 < 2 ^ W := (Nat.div_lt_iff_lt_mul Nat.zero_lt_two).mpr
      (by simpa [Nat.pow_succ] using h)
    rw [number,show rest (digits n) = digits (n / 2) by funext; rfl,ih lo]
    have := Nat.mod_add_div n 2
    simp only [digits,bit,decide_eq_true_eq]
    split <;> omega

theorem number_bound (W : Nat) (x : Stream) : number W x < 2 ^ W := by
  induction W generalizing x with
  | zero => exact Nat.zero_lt_one
  | succ W ih =>
    rw [number,Nat.pow_succ]
    have := ih (rest x)
    unfold bit
    split <;> omega

theorem read_iff (W : Nat) (x y : Stream) :
    number W x = number W y ↔ ∀ i, i < W → x i = y i := by
  induction W generalizing x y with
  | zero => simp [number]
  | succ W ih =>
    rw [number,number]
    constructor
    · intro h
      have split : x 0 = y 0 ∧ number W (rest x) = number W (rest y) := by
        cases a : x 0 <;> cases b : y 0 <;> simp [bit,a,b] at h ⊢ <;> omega
      intro i hi
      cases i with
      | zero => exact split.1
      | succ i => exact (ih _ _).mp split.2 i (Nat.lt_of_succ_lt_succ hi)
    · intro h
      have tail := (ih (rest x) (rest y)).mpr (fun i hi => h (i+1) (Nat.succ_lt_succ hi))
      rw [h 0 (Nat.zero_lt_succ _),tail]

theorem number_false (W : Nat) : number W (fun _ => false) = 0 :=
  (read_iff W _ (digits 0)).mpr (by
    have empty (i : Nat) : digits 0 i = false := by
      induction i with
      | zero => rfl
      | succ i ih => exact ih
    exact fun i _ => (empty i).symm) |>.trans (number_digits (Nat.pow_pos Nat.zero_lt_two))

def parity (a b c : Bool) := (a ^^ b) ^^ c
def majority (a b c : Bool) := (a && b) || ((a ^^ b) && c)

theorem half (a b c) :
    bit a + bit b + bit c = bit (parity a b c) + 2 * bit (majority a b c) := by
  cases a <;> cases b <;> cases c <;> decide

def carry (x y : Stream) : Stream
  | 0 => false
  | i+1 => majority (x i) (y i) (carry x y i)

def add (x y : Stream) : Stream := fun i => parity (x i) (y i) (carry x y i)

def Ripple (W : Nat) (x y c s : Stream) :=
  ∀ i, i < W → s i = parity (x i) (y i) (c i) ∧ c (i+1) = majority (x i) (y i) (c i)

theorem ripple_correct {W x y c s} (h : Ripple W x y c s) :
    number W x + number W y + bit (c 0) = number W s + 2 ^ W * bit (c W) := by
  induction W generalizing x y c s with
  | zero => simp [number]
  | succ W ih =>
    have tail : Ripple W (rest x) (rest y) (rest c) (rest s) :=
      fun i hi => h (i+1) (Nat.succ_lt_succ hi)
    have sum := ih tail
    have low := half (x 0) (y 0) (c 0)
    obtain ⟨a,b⟩ := h 0 (Nat.zero_lt_succ _)
    rw [← a,← b,Nat.zero_add] at low
    rw [show rest c W = c (W+1) from rfl,show rest c 0 = c 1 from rfl] at sum
    rw [number,number,number,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm]
    omega

theorem no_overflow {W : Nat} {x y : Stream}
    (safe : number W x + number W y < 2 ^ W) :
    number W (add x y) = number W x + number W y ∧ carry x y W = false := by
  have h : Ripple W x y (carry x y) (add x y) := fun _ _ => ⟨rfl,rfl⟩
  have total := ripple_correct h
  cases e : carry x y W <;> simp [e,carry,bit] at total ⊢
  · exact total.symm
  · omega

end JCA.Unary.Binary
