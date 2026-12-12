import JCA.DAG.BitCertificate
import JCA.DAG.CheckRun

namespace JCA.DAG
open Certificate

/-- All parameters of the scan budget occur positively. -/
theorem checkCost_mono {n m k d c r n' m' k' d' c' r' : Nat}
    (hn : n ≤ n') (hm : m ≤ m') (hk : k ≤ k') (hd : d ≤ d') (hc : c ≤ c') (hr : r ≤ r') :
    checkCost n m k d c r ≤ checkCost n' m' k' d' c' r' := by
  simp only [checkCost,scopeCost,rootCost,verifyCost,legalCost,acyclicCost,readyCost,
    tableCost,fireCost,chainCost,gateCost,closeCost,loopCost,roundCost,stepCost,probeCost]
  repeat' first
    | assumption
    | exact Nat.le_refl _
    | apply scan_mono
    | apply Nat.add_le_add
    | apply Nat.mul_le_mul
    | apply Nat.pow_le_pow_left


theorem certificateBound_mono {n m r n' m' r' : Nat} (hn : n ≤ n') (hm : m ≤ m')
    (hr : r ≤ r') : certificateBound n m r ≤ certificateBound n' m' r' := by
  simp only [certificateBound,rebuildBound,inspectionsBound,depthBound]
  repeat' first | assumption | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem maxBits_mono {q n k r q' n' k' r' : Nat}
    (hq : q ≤ q') (hn : n ≤ n') (hk : k ≤ k') (hr : r ≤ r') :
    maxBits q n k r ≤ maxBits q' n' k' r' := by
  simp only [maxBits,cellBits]
  repeat' first | assumption | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

variable {q n m r : Nat} {rank : Fin q → Nat}

/-- Decode first. The count covers only the graph procedure and is zero
    if the decoder rejects the bitstring. -/
def measured (arity : ∀ g, rank g ≤ r) (u : Mask n) (P : Problem rank n m) (K : Nat) (s : Bits) :
    Bool × Nat :=
  match (candidate rank n K).read s with
  | some (B,[]) =>
    let run := checkRun arity u P B.2
    (run.result,run.ticks)
  | _ => (false,0)

theorem measured_spec (arity : ∀ g, rank g ≤ r) (u : Mask n) (P : Problem rank n m)
    (K : Nat) (s : Bits) :
    (measured arity u P K s).1 = bitCheck u P K s ∧
    (measured arity u P K s).2 ≤ checkCost n m K P.assumptions.length P.goals.length r := by
  unfold measured bitCheck
  generalize (candidate rank n K).read s = parsed
  rcases parsed with _ | ⟨B,_|_⟩
  · exact ⟨rfl,Nat.zero_le _⟩
  · let run := checkRun arity u P B.2
    exact ⟨run.correct,Nat.le_trans run.bound
      (checkCost_mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_of_lt_succ B.1.isLt)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))⟩
  · exact ⟨rfl,Nat.zero_le _⟩

def bitPolynomial (l : Nat) := maxBits l l (certificateBound l l l) l
def workPolynomial (l : Nat) := checkCost l l (certificateBound l l l) l l l

/-- One parameter covers the signature size and maximum arity, variable
    and node counts and both lists of equations. The bit bound covers
    every accepted certificate. The scan bound covers rejected ones too. -/
theorem polynomial (A : Alphabet rank) (u : Mask n) {P : Problem rank n m}
    {D C : Constraint rank (Fin n)} (dp : P.Represents D C) (arity : ∀ g, rank g ≤ r) :
    let l := q + r + n + m + P.assumptions.length + P.goals.length
    let verify := measured arity u P (certificateBound n m r)
    (∀ s, (verify s).2 ≤ workPolynomial l) ∧
    (∀ s, (verify s).1 → s.length ≤ bitPolynomial l) ∧
    (HasPrefixAnswer (universal u) (fun _ : Unit => D) (fun _ => C) ↔
      ∃ s : Bits, s.length ≤ bitPolynomial l ∧ (verify s).1) := by
  intro l verify
  have h : certificateBound n m r ≤ certificateBound l l l :=
    certificateBound_mono (by omega) (by omega) (by omega)
  have size : maxBits q n (certificateBound n m r) r ≤ bitPolynomial l :=
    maxBits_mono (by omega) (by omega) h (by omega)
  have agree (s) := (measured_spec arity u P (certificateBound n m r) s).1
  refine ⟨fun s => Nat.le_trans (measured_spec arity u P _ s).2
    (checkCost_mono (by omega) (by omega) h (by omega) (by omega) (by omega)),?_,?_⟩
  · intro s ok
    exact Nat.le_trans (bitCheck_size arity ((agree s) ▸ ok)) size
  · simp only [verify,agree]
    constructor
    · intro ans
      obtain ⟨s,le,ok⟩ := (bit_certificate A u dp arity).mp ans
      exact ⟨s,Nat.le_trans le size,ok⟩
    · rintro ⟨_,_,ok⟩; exact bitCheck_sound A dp ok

end JCA.DAG
