import JCA.Unary.Circuit

namespace JCA.Unary.CNF
open Binary
variable {A X : Type}

def source (l : X → Nat) : A ⊕ X → Stream
  | .inl _ => digits 1
  | .inr x => digits (l x)

def sums (l : X → Nat) : Expr A X → Stream
  | [] => fun _ => false
  | z :: t => add (source l z) (sums l t)

/-- Evaluate all gates from the given lengths. -/
def model (l : X → Nat) : Wire A X → Bool
  | .fixed b => b
  | .input x i => digits (l x) i
  | .out z t i => sums l (z :: t) i
  | .carry z t i => carry (source l z) (sums l t) i
  | .prop z t i => source l z i ^^ sums l t i
  | .gen z t i => source l z i && sums l t i
  | .relay z t i => (source l z i ^^ sums l t i) && carry (source l z) (sums l t) i

theorem model_atom (l : X → Nat) (z : A ⊕ X) (i) :
    model l (atomBit z i) = source l z i := by cases z <;> rfl

theorem model_sum (l : X → Nat) (w : Expr A X) (i) :
    model l (sumBit w i) = sums l w i := by cases w <;> rfl

theorem model_stage (l : X → Nat) (z : A ⊕ X) (t i) :
    Models (model l) (addBit z t i) := by
  simp only [addBit,stage,combined,output,model_atom,model_sum]
  exact ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩

theorem max_sum {B : Nat} {l : X → Nat} (fits : ∀ x, l x < 2 ^ B) (w : Expr A X) :
    length l w ≤ w.length * 2 ^ B := by
  induction w with
  | nil => simp [length]
  | cons z t ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    cases z with
    | inl => exact Nat.add_le_add (Nat.pow_pos Nat.zero_lt_two) ih
    | inr x => exact Nat.add_le_add (Nat.le_of_lt (fits x)) ih

theorem safe_sum {B : Nat} {l : X → Nat} (fits : ∀ x, l x < 2 ^ B)
    {w : Expr A X} (small : w.length ≤ B) : length l w < 2 ^ width B := by
  have h : w.length < 2 ^ B := Nat.lt_of_le_of_lt small Nat.lt_two_pow_self
  have safe := Nat.lt_of_le_of_lt (max_sum fits w)
    (Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos Nat.zero_lt_two))
  rw [← Nat.pow_add] at safe
  exact Nat.lt_of_lt_of_le safe (Nat.pow_le_pow_right Nat.zero_lt_two (by unfold width; omega))

theorem model_word {B : Nat} {l : X → Nat} (fits : ∀ x, l x < 2 ^ B)
    {w : Expr A X} (small : w.length ≤ B) :
    number (width B) (sums l w) = length l w ∧ Models (model l) (emitWord (width B) w) := by
  induction w with
  | nil => exact ⟨number_false _,empty _⟩
  | cons z t ih =>
    obtain ⟨value,tail⟩ := ih (Nat.le_of_succ_le small)
    have exactSum :
        number (width B) (source l z) + number (width B) (sums l t) = length l (z :: t) := by
      rw [value]
      cases z with
      | inl =>
        have one : 1 < 2 ^ width B :=
          Nat.lt_of_le_of_lt (Nat.succ_pos _) Nat.lt_two_pow_self
        rw [length,source,number_digits one]
      | inr x =>
        have lim : l x < 2 ^ width B := Nat.lt_of_lt_of_le (fits x)
          (Nat.pow_le_pow_right Nat.zero_lt_two (by unfold width; omega))
        rw [length,source,number_digits lim]
    obtain ⟨total,final⟩ := no_overflow (Nat.lt_of_le_of_lt (Nat.le_of_eq exactSum) (safe_sum fits small))
    rw [emitWord,combined,adder,combined,combined,pinned,indexed,pinned]
    exact ⟨total.trans exactSum,⟨⟨⟨rfl,fun i _ => model_stage l z t i⟩,final⟩,tail⟩⟩

end JCA.Unary.CNF
