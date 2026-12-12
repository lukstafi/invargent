import JCA.OffsetRun.Prefix

namespace JCA.OffsetRun.FrontSize
open Direct Words Monadic
variable {X V B C I S : Type} {n : Nat}

theorem per_entry {f : X → CNF B} (xs : List X) {d : Nat} (h : ∀ x, d ≤ span (f x)) :
    xs.length * d ≤ span (xs.flatMap f) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,span_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (h _) ih

/-- Each inserted edge uses all ordered vertex pairs, including
    pairs whose reachability is unchanged. -/
theorem closure_size [DecidableEq V] (vs : List V) (R : Nat → V → V → B)
    (es : List (Edge B V)) :
    es.length * (vs.length * (vs.length * 37)) ≤ span (Direct.table vs R es) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨s,a,b⟩ := e
    rw [Direct.table,span_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (per_entry _ fun _ => per_entry _ fun _ => Nat.le_refl 37) ih

theorem topology_size [DecidableEq C] (ts : List (Tip C n)) (h : n ≤ ts.length)
    (i : I) (d c : Arcs C n) : n^4 * 148 ≤ span (topology ts i d c) := by
  have v : n+n ≤ (vertices ts).length := by
    simp only [vertices,names,List.length_append,List.length_map,List.length_ofFn]
    omega
  have e : n*n ≤ (Direct.insert (I := I) ts d).length := by
    rw [Direct.insert,List.length_append,flat_length _ _ (k := ts.length)
      (fun _ => List.length_map _),names,List.length_ofFn]
    exact Nat.le_trans (Nat.mul_le_mul_left n h) (Nat.le_add_left ..)
  have le := Nat.mul_le_mul e (Nat.mul_le_mul v (Nat.mul_le_mul_right 37 v))
  have eq : n^4 * 148 = n*n * ((n+n) * ((n+n) * 37)) := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc,
      Nat.mul_comm _ 37,Nat.mul_comm _ 148,Nat.mul_left_comm n 37]
    omega
  rw [eq,topology,span_append,span_append]
  exact Nat.le_add_right_of_le (Nat.le_add_right_of_le
    (Nat.le_trans le (closure_size ..)))

variable {rank : S → Nat} [DecidableEq S] [DecidableEq I] [Subsingleton (Letter rank)]
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n))

theorem clauses_lower :
    296 * (is.length * n^4) ≤ (Direct.sat U mono alphabet is D C).length := by
  let ts := leaves rank alphabet n
  have enough : n ≤ ts.length := by simp [ts,leaves,names]
  have base : is.length * (n^4 * 148) ≤ span (clauses U mono ts is D C) := by
    rw [clauses,span_append]
    exact Nat.le_trans (per_entry _ fun i => topology_size ts enough i _ _) (Nat.le_add_left ..)
  rw [← Nat.mul_assoc,Nat.mul_comm _ 148,span] at base
  rw [Direct.sat,Unary.Links.compile_size,Unary.Links.cost,Unary.Guarded.count]
  unfold ts at base
  omega

end JCA.OffsetRun.FrontSize
