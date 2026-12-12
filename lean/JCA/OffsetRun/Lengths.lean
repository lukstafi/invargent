import JCA.OffsetRun.Output
import JCA.GroupRun.Mass

namespace JCA.OffsetRun
open Offsets
open GroupRun (mass fee mass_cons mass_append map_bound flat_bound)
variable {S X A : Type} {rank : S → Nat} {n m k : Nat}

/-- Maximum length charged to a single tagged power. -/
def peak (n : Nat) := mark (span n) (span n) + 1

theorem tag_le (i : Fin n) (j : Port n) : tag i j ≤ peak n :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (within i j))
    (Nat.mul_le_mul (within i j) (within i j))) _

theorem count_mono (h : n ≤ m) : count n ≤ count m :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

theorem span_mono (h : n ≤ m) : span n ≤ span m := Nat.mul_le_mul h (count_mono h)

theorem peak_mono (h : n ≤ m) : peak n ≤ peak m := by
  have e := span_mono h
  have p := Nat.mul_le_mul e e
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul e (Nat.add_le_add_right (Nat.add_le_add p p) _)) p) _

theorem size_var (p : Pattern rank (Wire n)) : Colouring.size (p.sub var) = Colouring.size p := by
  induction p with
  | hole => rfl
  | node s args ih =>
    simp only [Pattern.sub,Colouring.size]
    exact congrArg (fun w => (List.ofFn w).sum + 1) (funext ih)

theorem mass_indexed (es : Clause rank n) : mass (indexed es) = mass es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [show indexed (e :: es) = number e :: indexed es from rfl,mass_cons,mass_cons,ih]
    simp only [fee,number,Eqn.map,size_var]

theorem grid_mass (f : Fin n → Port n → Eqn rank X) (d : Nat) (le : ∀ i j, fee (f i j) ≤ d) :
    mass (grid f) ≤ span n * d := by
  rw [span,Nat.mul_assoc]
  refine Nat.le_trans (flat_bound _ _ (count n * d) ?_) ?_
  · intro i
    simpa only [LowerRun.indices_length] using map_bound (LowerRun.indices _) _ _ (le i)
  · simp

theorem spell_size (w : List (Words.Letter rank)) (p : Pattern rank X) :
    Colouring.size (Words.spell w p) = Colouring.size p + w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [Words.spell,Words.step_size,ih,List.length_cons,Nat.add_assoc]

variable (s : Words.Signature rank)

theorem meet_mass (n : Nat) : mass (meet rank n) ≤ span n * 3 :=
  grid_mass _ _ (fun _ _ => Nat.le_refl _)

theorem pins_mass (n : Nat) : mass (pins s n) ≤ span n * 3 := by
  apply grid_mass
  simp [fee,Colouring.size,Words.base_size]

theorem up_mass (n : Nat) : mass (up s n) ≤ span n * (peak n + 3) := by
  apply grid_mass
  intro i j
  have := tag_le i j
  simp only [fee,spell_size,power,List.length_replicate,Colouring.size]
  omega

theorem down_mass (n : Nat) : mass (down s n) ≤ span n * (peak n + 3) := by
  apply grid_mass
  intro i j
  have := tag_le i j
  simp only [fee,spell_size,power,List.length_replicate,Colouring.size]
  omega

variable (gs : Fin k → Words.Gate A (Fin m))

theorem checks_mass : mass (checks s gs) ≤ k*4 := by
  refine Nat.le_trans (map_bound _ _ 4 ?_) ?_
  · intro j
    cases gs j <;> simp [fee,test,data,Colouring.size,Words.base_size,Words.step_size]
  · simp

theorem sample_mass : mass (sample s gs) ≤ m*3 + k*6 := by
  rw [sample,mass_append]
  refine Nat.add_le_add (Nat.le_trans (map_bound _ _ 3 ?_) ?_)
    (Nat.le_trans (flat_bound _ _ 6 ?_) ?_)
  · simp [fee,Colouring.size,Words.base_size]
  · simp
  · intro j
    cases gs j <;> simp [link,mass,Colouring.written,Colouring.size]
  · simp

end JCA.OffsetRun
