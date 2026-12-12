import JCA.LocalSlots.UniformLinear

namespace JCA.LocalSlots.Size
open Programs Pattern Branching

variable {S X H B : Type} {r : S → Nat} {d p v : Nat}

theorem flat (xs : List X) (f : X → List H) (n : Nat) (h : ∀ x, (f x).length = n) :
    (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem flat_le (xs : List X) (f : X → List H) (n : Nat) (h : ∀ x, (f x).length ≤ n) :
    (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h _)

theorem tuples (n : Nat) (xs : List H) :
    (Decision.tuples n fun _ => xs).length = xs.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Decision.tuples,Nat.pow_succ,Nat.mul_comm]
    exact flat _ _ _ fun _ => by rw [List.length_map,ih]

theorem product (xs : List H) :
    (LocalSlots.product xs).length = xs.length * xs.length :=
  flat _ _ _ fun _ => List.length_map _

def states (labels age : Nat) := 2 * (age+2)^labels

attribute [local instance] Decision.termEq
variable [DecidableEq S]

theorem quantity (table : List (Packet r)) :
    (Machine.states table).length =
      2 * (limit table + 1) ^ (Machine.book table).length := by
  apply flat
  intro b
  rw [List.length_map,tuples,List.length_ofFn]

theorem table_size (ps : List (Profile r)) (n : Nat) (table : List (Packet r))
    (allow : ∀ xs ∈ table, Learn.Over ps xs) (small : ∀ xs ∈ table, xs.length ≤ n) :
    (Machine.states table).length ≤ states ps.length n := by
  have labels : (Machine.book table).length ≤ ps.length := by
    apply Thesis.Tuples.length_bound (Fixed.dedup_unique _)
    intro a m
    obtain ⟨x,k,rfl⟩ := List.mem_map.mp ((Fixed.dedup_mem ..).mp m)
    obtain ⟨xs,mem,e⟩ := List.mem_flatten.mp k
    exact allow xs mem x e
  have len : (table.map List.length).foldr max 0 ≤ n := by
    apply max_le
    intro _ m
    obtain ⟨xs,mem,rfl⟩ := List.mem_map.mp m
    exact small xs mem
  have maxlen : limit table + 1 ≤ n+2 := by unfold limit; omega
  rw [quantity]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left maxlen _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) labels))

theorem stage_size (syms : Roster S) (ps : List (Profile r)) (n : Nat) :
    (Machine.states (Learn.stage syms ps (n+1))).length ≤ states ps.length n :=
  table_size ps n _ (fun _ mem => (Learn.invariant syms ps mem).1.2)
    (fun _ mem => Nat.le_trans (Nat.le_max_left ..)
      (Nat.le_of_lt_succ (Learn.invariant syms ps mem).2))

end JCA.LocalSlots.Size
