import JCA.BinaryCode.Wide.Image
import JCA.BinaryCode.Apply.Smallest

namespace JCA.BinaryCode.Branching
open RationalWire
open RationalCode (nodes nodes_node)

variable {S I C X : Type} {r : S → Nat} (L : Branching r)

private theorem ones (n : Nat) : (List.ofFn fun _ : Fin n => 1).sum = n := by
  induction n <;> simp [List.ofFn_succ, *,Nat.add_comm]

private theorem padded_sum (a b n : Nat) (h : 2 ≤ n) :
    (List.ofFn fun i : Fin n =>
      if i.val = 0 then a else if i.val = 1 then b else 1).sum =
        a + b + (n-2) := by
  obtain ⟨m,eq⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  subst n
  rw [List.ofFn_succ,List.sum_cons,List.ofFn_succ,List.sum_cons]
  simp [ones,Nat.add_assoc]

theorem atom_size : nodes (L.atom : Pattern r X) = 1 := by
  rw [atom,nodes_node]
  have nil (f : Fin (r L.a) → Nat) : List.ofFn f = [] :=
    List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn,L.nullary])
  rw [nil]; rfl

theorem pair_size (s t : Pattern r X) :
    nodes (L.pair s t) = nodes s + nodes t + (r L.f-2) + 1 := by
  rw [pair,nodes_node]
  have at_i (i : Fin (r L.f)) : nodes (L.pad L.atom s t i) =
      if i.val = 0 then nodes s else if i.val = 1 then nodes t else 1 := by
    unfold pad
    split
    · rfl
    · split
      · rfl
      · exact L.atom_size
  simp only [at_i,padded_sum _ _ _ L.wide]

/-- Count all written nodes, including holes. Each binary fork expands
    to one node with two useful children and rank(f) − 2 constants. -/
theorem term_size (p : Term X) :
    ∃ k, nodes p = 2*k+1 ∧ nodes (L.term p) = r L.f*k+1 := by
  induction p with
  | hole => exact ⟨0,rfl,rfl⟩
  | node g args ih =>
    cases g
    · exact ⟨0,rfl,L.atom_size⟩
    · obtain ⟨i,a,b⟩ := ih ⟨0,by decide⟩
      obtain ⟨j,c,d⟩ := ih ⟨1,by decide⟩
      refine ⟨i+j+1,?_,?_⟩
      · rw [nodes_node]
        simp only [bit,Binary.Signature.arity,if_true,List.ofFn_succ,List.ofFn_zero,
          List.sum_cons,List.sum_nil]
        change nodes (args ⟨0,by decide⟩) + (nodes (args ⟨1,by decide⟩) + 0) + 1 = _
        omega
      · change nodes (L.pair (L.term (args ⟨0,by decide⟩))
          (L.term (args ⟨1,by decide⟩))) = _
        rw [pair_size,b,d,Nat.mul_succ,Nat.mul_add]
        have := L.wide
        omega

theorem equation_size (e : Eqn bit X) :
    ∃ k, occurrences e = 2*k+2 ∧ occurrences (L.equation e) = r L.f*k+2 := by
  obtain ⟨i,a,b⟩ := L.term_size e.lhs
  obtain ⟨j,c,d⟩ := L.term_size e.rhs
  refine ⟨i+j,?_,?_⟩
  · rw [occurrences,a,c]; omega
  · simp only [occurrences,equation,b,d,Nat.mul_add]
    omega

theorem source_size [DecidableEq I] [DecidableEq C] [DecidableEq X]
    (M : Chains.System I C X) (b : Bool) :
    (∃ k, occurrences ((smallest M).D b) = 2*k+2 ∧
      occurrences ((L.source M).D b) = r L.f*k+2) ∧
    (∃ k, occurrences ((smallest M).C b) = 2*k+2 ∧
      occurrences ((L.source M).C b) = r L.f*k+2) := by
  rw [widen_source]
  exact ⟨L.equation_size _,L.equation_size _⟩

end JCA.BinaryCode.Branching
