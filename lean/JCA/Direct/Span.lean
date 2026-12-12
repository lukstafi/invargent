import JCA.Direct.Graph

namespace JCA.Direct
open Words Monadic
variable {B X V : Type}

/-- One unit for each clause and one for every literal in it. -/
def span (cs : CNF B) := cs.length + cs.flatten.length

@[simp] theorem span_nil : span ([] : CNF B) = 0 := rfl
@[simp] theorem span_append (a b : CNF B) : span (a ++ b) = span a + span b := by
  simp only [span,List.length_append,List.flatten_append]
  omega

@[simp] theorem span_force (x : B) (b) : span (force x b) = 2 := rfl

theorem span_flat {f : X → CNF B} (xs : List X) {m : Nat} (h : ∀ x, span (f x) ≤ m) :
    span (xs.flatMap f) ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,span_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h x)

theorem span_table [DecidableEq V] (vs : List V) (R : Nat → V → V → B)
    (es : List (Edge B V)) :
    span (table vs R es) ≤ vs.length * (vs.length * 2) +
      es.length * (vs.length * (vs.length * 37)) := by
  induction es with
  | nil =>
    rw [table,List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact span_flat _ fun _ => span_flat _ fun _ => Nat.le_refl _
  | cons e es ih =>
    obtain ⟨s,a,b⟩ := e
    rw [table,span_append,List.length_cons,Nat.succ_mul,← Nat.add_assoc,Nat.add_comm]
    exact Nat.add_le_add ih (span_flat _ fun _ => span_flat _ fun _ => Nat.le_refl 37)

variable {C I : Type} {n : Nat} [DecidableEq C]
    (ts : List (Tip C n)) (U : Fin n → Prop) [DecidablePred U]

def overhead (n t : Nat) := (2 + n * (1 + t + t * (t * 3))) + n * (t * (2 + n * 3))

theorem span_choices :
    span (choices (I := I) ts ++ order ts U) ≤ overhead n ts.length := by
  have len : (names n).length = n := List.length_ofFn
  rw [span_append,overhead,choices,span_append,span_force,order]
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    conv => rhs; lhs; rw [← len]
    apply span_flat
    intro x
    rw [uniqueAt,span_append]
    apply Nat.add_le_add
    · simp [span,Nat.add_comm]
    · apply span_flat
      intro t
      apply span_flat
      intro u
      split <;> simp [span]
  · conv => rhs; lhs; rw [← len]
    apply span_flat
    intro x
    apply span_flat
    intro t
    unfold orderAt
    split
    · cases t with
      | inl z => simp
      | inr p =>
        apply Nat.le_trans _ (Nat.le_add_left _ 2)
        conv => rhs; lhs; rw [← len]
        apply span_flat
        intro y
        split <;> simp [span]
    · simp

def rowSpan (n t d c : Nat) :=
  let v := t+n
  v * (v * 2) + (d + n * t) * (v * (v * 37)) + t * (t * 2) + c * 2

theorem span_topology (i : I) (d c : Arcs C n) :
    span (topology ts i d c) ≤ rowSpan n ts.length d.length c.length := by
  have len : (insert (I := I) ts d).length = d.length + n * ts.length := by
    simp [insert,names]
    generalize eq : List.ofFn (fun i : Fin n => i) = xs
    conv => rhs; lhs; rw [show n = xs.length by rw [← eq,List.length_ofFn]]
    clear eq
    induction xs <;> simp_all [Nat.succ_mul,Nat.add_comm]
  have size : (vertices ts).length = ts.length+n := by simp [vertices,names]
  simp only [topology,span_append,rowSpan]
  refine Nat.add_le_add ?_ ?_
  case refine_2 => apply span_flat; intro; exact Nat.le_refl _
  apply Nat.add_le_add
  · simpa only [len,size] using
      span_table (vertices ts) (Wire.path i) (insert ts d)
  · apply span_flat
    intro a
    apply span_flat
    intro b
    cases a <;> cases b <;> simp only [compatible,span_nil,Nat.zero_le]
    split <;> simp

end JCA.Direct
