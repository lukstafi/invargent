import JCA.LocalSlots.Support

namespace JCA.LocalSlots.Compile
open Programs Pattern Branching

variable {S X H : Type} {r : S → Nat} {d : Nat}
    {ps : List (Profile r)} {words : List (Pattern (wire r) Nat)}
    {xs ys : Packet r}

attribute [local instance] Decision.termEq
variable [DecidableEq S]

theorem length (mem : xs ∈ table ps words) : xs.length ≤ ps.length * words.length := by
  have hit := sublist (List.mem_filter.mp mem).1
  have len : (grid ps words).length = ps.length * words.length :=
    Size.flat _ _ _ fun _ => List.length_map _
  rw [← len]
  exact Nat.le_trans hit.length_le (Thesis.Tuples.length_bound (Fixed.dedup_unique _)
    (fun _ => (Fixed.dedup_mem ..).mp))

theorem states : (Machine.states (table ps words)).length ≤
    Size.states ps.length (ps.length * words.length) :=
  Size.table_size ps _ _ (fun _ mem _ e => (grid_member mem e).1) (fun _ => length)

variable (syms : Roster S) {p : Nat} (rank : ∀ s, r s ≤ p)
include rank

omit [DecidableEq S] in
theorem pairs :
    (catalog r syms d).length * (Linear.words r syms d).length ≤
      Size.age p syms.items.length d :=
  Nat.le_trans (Nat.mul_le_mul (Size.label_bound syms rank) (Size.shape_bound syms rank))
    (Nat.le_max_left ..)

theorem bounds :
    let t := table (catalog r syms d) (Linear.words r syms d)
    t.length ≤ 2^(Size.age p syms.items.length d) ∧
      (Machine.states t).length ≤ Size.upper p syms.items.length d := by
  exact ⟨Nat.le_trans size (Nat.pow_le_pow_right (by decide) (pairs syms rank)),
    Nat.le_trans states (Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right (pairs syms rank) _) _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Size.label_bound syms rank))))⟩

omit rank [DecidableEq S] in
/-- One operation of arity two and two constants. The table size and
    number of states both have matching tower height. -/
theorem binary (d : Nat) :
    let r := Colours.rank 2 2
    let syms := Colours.alphabet 2
    let t := table (catalog r syms (d+2)) (Linear.words r syms (d+2))
    let R := Machine.reader t
    Linear.Recognizes R (d+2) ∧
      2^(2^(2^(d+1))) ≤ t.length ∧ t.length ≤ 2^(Size.age 2 3 (d+2)) ∧
      2^(2^(2^(d+1))) ≤ R.states.length ∧ R.states.length ≤ Size.upper 2 3 (d+2) := by
  have h := @recognizes _ _ (Colours.rank 2 2) (Colours.alphabet 2) (d+2)
  have small := bounds (Colours.alphabet 2) (r := Colours.rank 2 2) (p := 2)
    (d := d+2) (by rintro (_|_) <;> simp [Colours.rank])
  exact ⟨h,Colours.table_lower (Nat.succ_pos 1) 2 d _ h,small.1,
    Colours.states_lower (Nat.succ_pos 1) 2 d _ h,small.2⟩

end JCA.LocalSlots.Compile
