import JCA.LocalSlots.Growth
import JCA.LocalSlots.States

namespace JCA.LocalSlots.Size
open Programs Pattern Branching

variable {S X H B : Type} {r : S → Nat} {d p v : Nat}

def square (n : Nat) := n*n

def parameters (p l d : Nat) := square (trees p l 1 (d+1))

def labels (p l d : Nat) := square (square (trees p l ((p+1)^(d+d)) (d+d)))

def shapes (p l d : Nat) := trees (max p 2) (l+2) (parameters p l d) (d+d)

def age (p l d : Nat) :=
  max (labels p l d * shapes p l d) (max (d+d) (parameters p l d))

/-- A closed bound on the state count using just maximum rank p,
    number of old symbols l and height d. -/
def upper (p l d : Nat) := states (labels p l d) (age p l d)

theorem monotone {k n : Nat} (h : k ≤ n) : square k ≤ square n := Nat.mul_le_mul h h

variable (syms : Roster S) (rank : ∀ s, r s ≤ p)
include rank

theorem param_bound :
    (Linear.names r syms d).length ≤ parameters p syms.items.length d := by
  rw [Linear.names,product]
  exact monotone (terms _ _ rank)

theorem label_bound :
    (catalog r syms d).length ≤ labels p syms.items.length d := by
  rw [catalog,product,product,universeTerms]
  apply monotone
  apply monotone
  apply Nat.le_trans (terms _ _ rank)
  rw [List.length_range]
  exact Nat.pow_le_pow_left
    (Nat.succ_le_succ (Nat.add_le_add_left (placeholder syms rank) _)) _

theorem shape_bound :
    (Linear.words r syms d).length ≤ shapes p syms.items.length d := by
  have wire_rank (s) : wire r s ≤ max p 2 := by
    rcases s with s|(_|_)
    · exact Nat.le_trans (rank s) (Nat.le_max_left ..)
    · exact Nat.zero_le _
    · exact Nat.le_max_right ..
  apply Nat.le_trans (terms _ _ wire_rank)
  rw [List.length_range,Learn.letters,List.length_cons,List.length_cons,List.length_map]
  exact Nat.pow_le_pow_left
    (Nat.succ_le_succ (Nat.add_le_add_left (param_bound syms rank) _)) _

theorem stage_bound : Linear.age r syms d ≤ age p syms.items.length d := by
  have len : Linear.cutoff r syms d = (catalog r syms d).length * (Linear.words r syms d).length :=
    flat _ _ _ fun _ => List.length_map _
  rw [Linear.age,len,age]
  exact Nat.max_le.mpr
    ⟨Nat.le_trans (Nat.mul_le_mul (label_bound syms rank) (shape_bound syms rank))
        (Nat.le_max_left ..),
      Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_max_left ..,
        Nat.le_trans (param_bound syms rank) (Nat.le_max_right ..)⟩) (Nat.le_max_right ..)⟩

/-- The cache for linear declarations has a triply exponential state
    bound as a function of d at fixed rank and alphabet. -/
theorem state_bound [DecidableEq S] :
    (Machine.reader (Linear.cache r syms d)).states.length ≤ upper p syms.items.length d := by
  apply Nat.le_trans (stage_size syms _ _)
  exact Nat.mul_le_mul_left _ (Nat.le_trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (stage_bound syms rank) _) _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (label_bound syms rank)))

omit rank in
theorem binary (d : Nat) :
    let r := Colours.rank 2 2
    let R := Machine.reader (Linear.cache r (Colours.alphabet 2) (d+2))
    Linear.Recognizes R (d+2) ∧
      2^(2^(2^(d+1))) ≤ R.states.length ∧ R.states.length ≤ upper 2 3 (d+2) := by
  have h := @Linear.recognizes _ _ (Colours.rank 2 2) (Colours.alphabet 2) (d+2)
  exact ⟨h,Colours.states_lower (Nat.succ_pos 1) 2 d _ h,
    state_bound (Colours.alphabet 2)
      (r := Colours.rank 2 2) (p := 2) (by rintro (_|_) <;> simp [Colours.rank])⟩

end JCA.LocalSlots.Size
