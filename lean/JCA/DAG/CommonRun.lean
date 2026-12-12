import JCA.DAG.Common
import JCA.DAG.Machine

namespace JCA.DAG.Family
open Certificate

variable {S : Type} {rank : S → Nat} {q n m k t r K : Nat}

theorem row_length (E : Vector (Edges (Fin m)) t) (i : Fin t) :
    (E.get i).length ≤ ((rows t).flatMap E.get).length := by
  rw [List.length_flatMap]
  exact in_sum (List.mem_map.mpr ⟨i,(Space.fin t).complete i,rfl⟩)

def cost (n m t K d c r : Nat) :=
  let single := checkCost n m K d c r
  chainCost single (scanCost t single)

/-- The pooled test and all row tests fit within t+1 graph checks of
    the pooled size, plus the outer conjunction and scan. -/
def verifyRun [DecidableEq S] (arity : ∀ g, rank g ≤ r) (u : Mask n)
    (F : Family rank n m t) (B : Plan rank n k) (le : k ≤ K) :
    Run (verify u F B) (cost n m t K F.pooled.assumptions.length F.pooled.goals.length r) :=
  let common := (checkRun arity u F.activation B).weaken
    (checkCost_mono (Nat.le_refl _) (Nat.le_refl _) le (Nat.le_refl _)
      (Nat.zero_le F.pooled.goals.length) (Nat.le_refl _))
  let one := fun i => (checkRun arity u (F.row i) B).weaken
    (checkCost_mono (Nat.le_refl _) (Nat.le_refl _) le (row_length F.assumptions i)
      (row_length F.goals i) (Nat.le_refl _))
  common.conj ((Run.all (p := fun i => check u (F.row i) B) one (rows t)).weaken
    (scan_mono (by simp [rows]) (Nat.le_refl _)))

section
variable {rank : Fin q → Nat}

def bitCheck (u : Mask n) (F : Family rank n m t) (K : Nat) (w : Bits) : Bool :=
  match (candidate rank n K).exactly w with
  | some B => verify u F B.2
  | none => false

theorem bit_certificate (A : Alphabet rank) (u : Mask n) {F : Family rank n m t}
    {D C : Fin t → Constraint rank (Fin n)} (h : F.Represents D C)
    (arity : ∀ g, rank g ≤ r) (le : n * volume r (jointDepth n m t) ≤ K) :
    Common (universal u) D C ↔
      ∃ w : Bits, w.length ≤ maxBits q n K r ∧ bitCheck u F K w := by
  rw [certificate A u h arity le]
  constructor
  · rintro ⟨k,bound,B,ok⟩
    let W : Candidate rank n K := ⟨⟨k,Nat.lt_succ_of_le bound⟩,B⟩
    refine ⟨_,candidate_size rank arity W,?_⟩
    rw [bitCheck,((candidate rank n K).exactly_iff _ W).mpr rfl]
    exact ok
  · rintro ⟨w,_,ok⟩
    unfold bitCheck at ok
    split at ok
    · rename_i W _
      exact ⟨_,Nat.le_of_lt_succ W.1.isLt,W.2,ok⟩
    · contradiction

end
end JCA.DAG.Family
