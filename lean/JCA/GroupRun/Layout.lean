import JCA.Groups.Reduction

namespace JCA.GroupRun
open Groups

/-- One block per group. Shorter groups leave unused slots at the
    ends of their blocks. -/
def stride (n : Nat) := n*(n+2)
def count (n : Nat) := n + 2*(n*stride n)

variable {S : Type} {rank : S → Nat} {n : Nat}

theorem width_bound (i : Fin n) : width i + 1 ≤ stride n := by
  have := Nat.mul_le_mul_left (n+2) i.isLt
  rw [Nat.mul_succ,Nat.mul_comm (n+2) n] at this
  unfold width stride
  omega

def slot (i : Fin n) (j : Port i) := i.val*stride n + j.val

theorem slot_lt (i : Fin n) (j : Port i) : slot i j < n*stride n := by
  have h := Nat.mul_le_mul_right (stride n) i.isLt
  rw [Nat.succ_mul] at h
  have := width_bound i
  unfold slot
  omega

theorem slot_sep {i x : Fin n} (lt : i < x) (j : Port i) (u : Port x) :
    slot i j < slot x u := by
  have h := Nat.mul_le_mul_right (stride n) (show i.val+1 ≤ x.val from lt)
  rw [Nat.succ_mul] at h
  have := width_bound i
  unfold slot
  omega

theorem same_slot {i x : Fin n} {j : Port i} {u : Port x} (eq : slot i j = slot x u) :
    i = x := by
  have a : ¬i < x := fun h => Nat.ne_of_lt (slot_sep h j u) eq
  have b : ¬x < i := fun h => Nat.ne_of_lt (slot_sep h u j) eq.symm
  omega

def index : Wire n → Fin (count n)
  | .z i => ⟨i.val,by unfold count; omega⟩
  | .h i j => ⟨n + 2*slot i j,by have := slot_lt i j; unfold count; omega⟩
  | .y i j => ⟨n + 2*slot i j + 1,by have := slot_lt i j; unfold count; omega⟩

theorem injective {x y : Wire n} (eq : index x = index y) : x = y := by
  have h := congrArg Fin.val eq
  cases x <;> cases y <;> simp only [index] at h <;> try omega
  · exact congrArg Wire.z (Fin.ext h)
  all_goals
    rename_i i j r u
    have e : slot i j = slot r u := by omega
    obtain rfl := same_slot e
    have : j = u := Fin.ext (Nat.add_left_cancel e)
    rw [this]

def var (w : Wire n) : Pattern rank (Fin (count n)) := .hole (index w)

def number (e : Eqn rank (Wire n)) := e.map var
def lift (es : Clause rank n) := es.map number

@[simp] theorem lift_append (xs ys : Clause rank n) :
    lift (xs ++ ys) = lift xs ++ lift ys := List.map_append

@[simp] theorem lift_holds (es : Clause rank n) (v : Fin (count n) → Tree rank) :
    Holds (lift es) v ↔ Holds es (v ∘ index) := holds_map es var v

end JCA.GroupRun
