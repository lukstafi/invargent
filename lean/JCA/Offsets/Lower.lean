import JCA.Offsets.Reduction

namespace JCA.Offsets
open Wire Words Certificate
variable {S A B : Type} {rank : S → Nat} {m k : Nat} (s : Signature rank)

theorem nodes_le (mono : Monadic.Mono rank) (t : Tree rank) : t.nodes ≤ t.depth := by
  induction t with
  | node g args ih =>
    have one (n : Nat) (le : n ≤ 1) (xs : Fin n → Nat) :
        (List.ofFn xs).sum = (List.ofFn xs).foldr max 0 := by
      match n with
      | 0 => rfl
      | 1 => simp [List.ofFn_succ]
      | _+2 => omega
    rw [Tree.nodes,one _ (mono g)]
    apply Nat.succ_le_of_lt
    apply Nat.lt_of_le_of_lt _ (show (Tree.node g args).depth - 1 < _ from by
      rw [Tree.depth]; omega)
    apply JCA.max_le
    intro v h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    have := Tree.shallower args i
    have := ih i
    omega

/-- Any equation DAG presenting an answer bounds the least possible
    peak among all arithmetic solutions. No common witness is assumed. -/
theorem bounded (mono : Monadic.Mono rank) (gs : Fin k → Gate A (Fin m))
    {E : Constraint rank (Wire (m+k) ⊕ B)} {nodes}
    (closed : Closed nodes) (written : Contains nodes E)
    (answer : Answers (pre s (sample s gs)) (post s (checks s gs)) (projects E)) :
    ∃ l, (∀ j, arithmetic l (gs j)) ∧ ∀ i, l i ≤ (nodes.filter built).length := by
  obtain ⟨a,sat,d⟩ := (answer false).1
  obtain ⟨f,small,le⟩ := small_model ⟨s.a,s.arity⟩ closed written sat
  have hit : Holds (meet rank (m+k)) (f ∘ a) :=
    (meet_iff _).mpr fun i j => congrArg f ((meet_iff _).mp d i j)
  refine ⟨_,observed s gs mono answer small hit,fun i => ?_⟩
  let t := a (z (Fin.castAdd k i))
  change height (f t) ≤ _
  have := nodes_le mono (f t)
  have := le t
  unfold height
  omega

end JCA.Offsets
