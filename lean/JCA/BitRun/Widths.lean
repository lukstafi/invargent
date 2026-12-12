import JCA.BitRun.Payload
import JCA.Direct.Polynomial

namespace JCA.BitRun
open Direct Words Monadic
variable {B X V C I S : Type} {n : Nat}

def Short (q : Nat) (cs : CNF B) := ∀ c ∈ cs, c.length ≤ q

theorem logic_append (cs ds : CNF B) : logic (cs ++ ds) = logic cs + logic ds := by
  induction cs with
  | nil => simp [logic]
  | cons c cs ih => simp [logic,ih,Nat.add_assoc]

theorem logic_short {q : Nat} {cs : CNF B} (h : Short q cs) : logic cs ≤ (q+1) * span cs := by
  induction cs with
  | nil => simp [logic]
  | cons c cs ih =>
    obtain ⟨le,tail⟩ := List.forall_mem_cons.mp h
    have size : span (c :: cs) = (c.length + 1) + span cs := by
      simp only [span,List.length_cons,List.flatten_cons,List.length_append]
      omega
    rw [logic,Nat.pow_two,size,Nat.mul_add (q+1)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ le)) (ih tail)

theorem short_append {q : Nat} {cs ds : CNF B} (h : Short q cs) (k : Short q ds) :
    Short q (cs ++ ds) := List.forall_mem_append.mpr ⟨h,k⟩

theorem short_each {q : Nat} {xs : List X} {f : X → CNF B} (h : ∀ x, Short q (f x)) :
    Short q (xs.flatMap f) := List.forall_mem_flatMap.mpr (fun x _ => h x)

/-- Long clauses occur only in the choice of tips. -/
theorem short_choices [DecidableEq C] (ts : List (Tip C n))
    (U : Fin n → Prop) [DecidablePred U] :
    Short (ts.length+2) (choices (I := I) ts ++ order ts U) := by
  rw [choices,order]
  apply short_append
  · refine short_append (by simp [Short,force]) (short_each fun x => ?_)
    rw [uniqueAt]
    refine short_append (by simp [Short]) (short_each fun t => short_each fun u => ?_)
    split <;> simp [Short]
  · refine short_each fun x => short_each fun t => ?_
    unfold orderAt
    split
    · cases t with
      | inl => simp [Short,force]
      | inr =>
        apply short_each
        intro y
        split <;> simp [Short]
    · simp [Short]

theorem short_table [DecidableEq V] (vs : List V) (R : Nat → V → V → B)
    (es : List (Edge B V)) : Short 4 (table vs R es) := by
  induction es with
  | nil =>
    rw [table]
    exact short_each fun _ => short_each fun _ => by simp [Short,force]
  | cons e es ih =>
    obtain ⟨s,a,b⟩ := e
    rw [table]
    exact short_append (short_each fun _ => short_each fun _ => by simp [Short,update]) ih

theorem short_topology [DecidableEq C] (ts : List (Tip C n)) (i : I) (d c : Arcs C n) :
    Short 4 (topology ts i d c) := by
  unfold topology
  refine short_append (short_append (short_table _ _ _) (short_each fun a => short_each fun b => ?_))
    (short_each fun p => by simp [Short,force])
  cases a <;> cases b <;> simp [compatible,Short,force]

end JCA.BitRun
