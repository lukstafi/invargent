import JCA.Words.Marker

namespace JCA.PairWords.Code
open Words (Signature Letter)
variable {A S : Type} {rank : S → Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat)

def letter (a : A) := s.g :: s.g :: List.replicate (f a + 1) b

def encode (w : List A) := w.flatMap (letter s b f)

def Good (y : List (Letter rank)) := y = [] ∨ ∃ z, y = s.g :: s.g :: z

@[simp] theorem encode_nil : encode s b f [] = [] := rfl

theorem encode_cons (a : A) (w : List A) :
    encode s b f (a::w) = letter s b f a ++ encode s b f w := rfl

theorem encode_append (u v : List A) :
    encode s b f (u ++ v) = encode s b f u ++ encode s b f v := List.flatMap_append

theorem good (w : List A) : Good s (encode s b f w) := by
  cases w with
  | nil => exact .inl rfl
  | cons a w => exact .inr ⟨List.replicate (f a + 1) b ++ encode s b f w,rfl⟩

theorem letter_length (a : A) : (letter s b f a).length = f a + 3 := by
  simp [letter]

theorem encode_length (w : List A) :
    (encode s b f w).length = (w.map f).sum + 3 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [encode_cons,List.length_append,letter_length,ih,List.map_cons,List.sum_cons,
      List.length_cons]
    omega

theorem length_bound (w : List A) (k : Nat) (le : ∀ a ∈ w, f a ≤ k) :
    (encode s b f w).length ≤ (k+3) * w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons a w ih =>
    have := ih (fun x h => le x (.tail _ h))
    have := le a (.head _)
    rw [encode_cons,List.length_append,letter_length,List.length_cons,Nat.mul_succ]
    omega

open scoped Classical

private noncomputable def count : List (Letter rank) → Nat
  | [] => 0
  | x::xs => if x = b then count xs + 1 else 0

private noncomputable def read : Nat → List A
  | 0 => []
  | i+1 => if h : ∃ a, f a = i then [h.choose] else []

/-- Read each g together with the maximal run of b's immediately
    following it. Ignore missing and unassigned run lengths. -/
noncomputable def decode : List (Letter rank) → List A
  | [] => []
  | x::xs =>
    if x = s.g then read f (count b xs) ++ decode xs
    else decode xs

@[simp] theorem decode_nil : decode s b f [] = [] := rfl

variable (ne : s.g ≠ b) (inj : ∀ {x y : A}, f x = f y → x = y)

private theorem count_replicate (n : Nat) : count b (List.replicate n b) = n := by
  induction n <;> simp [List.replicate_succ,count, *]

include ne

private theorem count_append (x y : List (Letter rank)) (h : y = [] ∨ ∃ t, y = s.g :: t) :
    count b (x ++ y) = count b x := by
  induction x with
  | nil =>
    rcases h with rfl | ⟨z,rfl⟩
    · rfl
    · simp [count,ne]
  | cons a x ih => simp only [List.cons_append,count,ih]

/-- At this boundary no run in the left word can extend into the right
    word. The left word need not itself come from the encoder. -/
theorem decode_separated (x y : List (Letter rank)) (h : y = [] ∨ ∃ t, y = s.g :: t) :
    decode s b f (x ++ y) = decode s b f x ++ decode s b f y := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    simp only [List.cons_append,decode,count_append s b ne x y h,ih]
    split <;> simp [List.append_assoc]

omit ne in
private theorem separated (y : List (Letter rank)) (h : Good s y) :
    y = [] ∨ ∃ t, y = s.g :: t := by
  rcases h with rfl | ⟨z,rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_,rfl⟩

theorem decode_append (x y : List (Letter rank)) (h : Good s y) :
    decode s b f (x ++ y) = decode s b f x ++ decode s b f y :=
  decode_separated s b f ne x y (separated s y h)

private theorem ignore_replicate (n : Nat) : decode s b f (List.replicate n b) = [] := by
  induction n <;> simp [List.replicate_succ,decode,Ne.symm ne, *]

include inj

omit ne in
private theorem read_self (a : A) : read f (f a + 1) = [a] := by
  have h : ∃ x, f x = f a := ⟨a,rfl⟩
  rw [read,dif_pos h,inj h.choose_spec]

theorem letter_separated (a : A) (y : List (Letter rank))
    (h : y = [] ∨ ∃ t, y = s.g :: t) :
    decode s b f (letter s b f a ++ y) = a :: decode s b f y := by
  rw [decode_separated s b f ne _ y h]
  simp [letter,decode,count,ne,count_replicate,read_self f inj,ignore_replicate s b f ne,
    show read f 0 = [] from rfl]

theorem decode_letter (a : A) (y : List (Letter rank)) (h : Good s y) :
    decode s b f (letter s b f a ++ y) = a :: decode s b f y :=
  letter_separated s b f ne inj a y (separated s y h)

theorem decode_encode (w : List A) : decode s b f (encode s b f w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [encode_cons,decode_letter s b f ne inj _ _ (good s b f w),ih]

theorem injective {x y : List A} (eq : encode s b f x = encode s b f y) : x = y := by
  simpa only [decode_encode s b f ne inj] using congrArg (decode s b f) eq

-- Cutting inside a code word can lose the letter. The boundary
-- condition on the right operand matters.
example (a : A) :
    let x := [s.g,s.g]
    let y := List.replicate (f a + 1) b
    decode s b f (x ++ y) ≠ decode s b f x ++ decode s b f y := by
  have left : decode s b f [s.g,s.g] = [] := by simp [decode,count,ne,read]
  intro x y
  rw [left,ignore_replicate s b f ne]
  change decode s b f (letter s b f a) ≠ [] ++ []
  rw [← List.append_nil (letter s b f a)]
  rw [decode_letter s b f ne inj a [] (.inl rfl)]
  simp

end JCA.PairWords.Code
