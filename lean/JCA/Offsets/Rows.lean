import JCA.Offsets.Cover
import JCA.Tandem.Growth

namespace JCA.Offsets
open Words Pattern
variable {S X : Type} {rank : S → Nat} {n : Nat}

inductive Wire (n : Nat) where
  | z (i : Fin n)
  | h (i : Fin n)
  | y (i : Fin n)
  | marker (i : Fin n) (j : Port n)
  | copy (i : Fin n) (j : Port n)

open Wire

abbrev Clause (rank : S → Nat) (n : Nat) := Constraint rank (Wire n)

def grid (f : Fin n → Port n → X) := (LowerRun.indices n).flatMap
  fun i => (LowerRun.indices (count n)).map (f i)

theorem each (f : Fin n → Port n → X) (P : X → Prop) :
    (∀ x ∈ grid f, P x) ↔ ∀ i j, P (f i j) := by
  simp only [grid,List.forall_mem_flatMap,List.forall_mem_map,LowerRun.covered,forall_const]

def wires (n : Nat) : List (Wire n) :=
  (LowerRun.indices n).flatMap (fun i => [z i,h i,y i]) ++ grid marker ++ grid copy

theorem listed (x : Wire n) : x ∈ wires n := by
  have all (f : Fin n → Port n → Wire n) (i j) : f i j ∈ grid f :=
    (each f (fun a => a ∈ grid f)).mp (fun _ m => m) i j
  cases x with
  | marker i j => exact List.mem_append_left _ (List.mem_append_right _ (all _ i j))
  | copy i j => exact List.mem_append_right _ (all _ i j)
  | _ => simp [wires,LowerRun.covered]

variable (s : Signature rank)

def power (d : Nat) := List.replicate d s.g

def meet (rank : S → Nat) (n : Nat) : Clause rank n :=
  grid fun i j => ⟨hole (copy i j),hole (z i)⟩

def pins (n : Nat) : Clause rank n :=
  grid fun i j => ⟨hole (marker i j),lift s.base⟩

def upBy (w : Labels n) : Clause rank n :=
  grid fun i j => ⟨hole (marker i j),spell (power s (w i j)) (hole (h i))⟩

def downBy (w : Labels n) : Clause rank n :=
  grid fun i j => ⟨hole (copy i j),spell (power s (w i j)) (hole (y i))⟩

def preBy (w : Labels n) (sample : Clause rank n) : Bool → Clause rank n
  | false => meet rank n
  | true => upBy s w ++ downBy s w ++ sample

abbrev up (n : Nat) : Clause rank n := upBy s tag
abbrev down (n : Nat) : Clause rank n := downBy s tag

def pre (sample : Clause rank n) : Bool → Clause rank n
  | false => meet rank n
  | true => up s n ++ down s n ++ sample

def post (low : Clause rank n) : Bool → Clause rank n
  | false => pins s n ++ low
  | true => []

variable (g : Wire n → Tree rank)

theorem meet_iff : Holds (meet rank n) g ↔ ∀ i j, g (copy i j) = g (z i) := by
  rw [Holds,meet,each]; rfl

theorem pins_iff : Holds (pins s n) g ↔ ∀ i j, g (marker i j) = s.base := by
  rw [Holds,pins,each]; simp only [eval_lift,Pattern.eval]

theorem upBy_iff (w : Labels n) : Holds (upBy s w) g ↔
    ∀ i j, g (marker i j) = applyWord (power s (w i j)) (g (h i)) := by
  rw [Holds,upBy,each]; simp only [eval_spell,Pattern.eval]

theorem downBy_iff (w : Labels n) : Holds (downBy s w) g ↔
    ∀ i j, g (copy i j) = applyWord (power s (w i j)) (g (y i)) := by
  rw [Holds,downBy,each]; simp only [eval_spell,Pattern.eval]

theorem up_iff : Holds (up s n) g ↔
    ∀ i j, g (marker i j) = applyWord (power s (tag i j)) (g (h i)) := upBy_iff s g tag

theorem down_iff : Holds (down s n) g ↔
    ∀ i j, g (copy i j) = applyWord (power s (tag i j)) (g (y i)) := downBy_iff s g tag

theorem both (u v : Clause rank n) :
    Holds (u ++ v) g ↔ Holds u g ∧ Holds v g := List.forall_mem_append

end JCA.Offsets
