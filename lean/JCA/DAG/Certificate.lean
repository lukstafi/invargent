import JCA.DAG.Encode

namespace JCA.DAG
open Certificate

variable {S : Type} {rank : S → Nat} {n m k r : Nat}
    {D C : Constraint rank (Fin n)} {P : Problem rank n m} [DecidableEq S]

theorem has_plan {b : Bodies rank n} (h : Small b k) :
    ∃ j, j ≤ k ∧ ∃ B : Plan rank n j, B.Realizes b := by
  obtain ⟨ts,closed,roots,le⟩ := h
  exact ⟨_,le,_,realizes_encode ts closed b roots⟩

theorem bounded_iff (A : Alphabet rank) (u : Mask n) (dp : P.Represents D C) (k : Nat) :
    (∃ b, Strategy (universal u) b ∧ Checks D C b ∧ Small b k) ↔
    ∃ j, j ≤ k ∧ ∃ B : Plan rank n j, check u P B := by
  constructor
  · rintro ⟨b,scope,checks,small⟩
    obtain ⟨j,le,B,db⟩ := has_plan small
    exact ⟨j,le,B,(check_iff_of_realizes A u dp db).mpr ⟨scope,checks⟩⟩
  · rintro ⟨j,le,B,ok⟩
    have ord := (accepted A ok).2
    have db : B.Realizes (fun x => ord.expand (B.roots.get x)) := ⟨_,ord.denotes,fun _ => rfl⟩
    obtain ⟨s,c⟩ := (check_iff_of_realizes A u dp db).mp ok
    exact ⟨_,s,c,db.small.weaken le⟩

/-- FSCD one-implication certificate with a concrete executable verifier.
    All input and strategy pointers are explicit and bounded. No order,
    sharing or well-foundedness promise is imposed on the strategy. -/
theorem certificate (A : Alphabet rank) (u : Mask n) (dp : P.Represents D C)
    (arity : ∀ g, rank g ≤ r) :
    HasPrefixAnswer (universal u) (fun _ : Unit => D) (fun _ => C) ↔
    ∃ k, k ≤ certificateBound n m r ∧ ∃ B : Plan rank n k, check u P B := by
  obtain ⟨W,len⟩ := dp.written
  rw [Certificate.certificate A _ W arity,len,bounded_iff A u dp]

def mask (U : Fin n → Prop) [DecidablePred U] : Mask n := Vector.ofFn fun i => decide (U i)

@[simp] theorem universal_mask (U : Fin n → Prop) [DecidablePred U] : universal (mask U) = U := by
  funext i
  simp [universal,mask,get_ofFn]

/-- Start from equations alone. The input graph contains one node per
    distinct subterm. Encoding is outside the verifier. -/
theorem raw_certificate (A : Alphabet rank) (U : Fin n → Prop) [DecidablePred U]
    (D C : Constraint rank (Fin n)) (arity : ∀ g, rank g ≤ r) :
    HasPrefixAnswer U (fun _ : Unit => D) (fun _ => C) ↔
    ∃ k, k ≤ certificateBound n (Decision.written D C).nodes.length r ∧
      ∃ B : Plan rank n k, check (mask U) (encodeProblem (Decision.written D C)) B := by
  simpa only [universal_mask] using
    certificate A (mask U) (represents_encode (Decision.written D C)) arity

end JCA.DAG
