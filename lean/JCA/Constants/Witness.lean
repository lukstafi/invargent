import JCA.Constants.Certificate
import JCA.DAG.MachineRun

namespace JCA.Constants.Verifier
open DAG

variable {q n m t : Nat} (rank : Fin q → Nat)

abbrev Witness (rank : Fin q → Nat) (n : Nat) := Mask n × DAG.Candidate rank n n

def witness (n : Nat) : Codec (Witness rank n) :=
  (Codec.bool.vec n).prod (candidate rank n n)

def witnessRate := Reader.prodRate (Reader.vecRate 1) Reader.witnessRate

def readWitness (n : Nat) : Reader (witness rank n).read witnessRate :=
  Reader.prod (Reader.vec Reader.bool (by intro; exact Nat.succ_pos _) n)
    (Reader.witness rank n n)

def bits (q n : Nat) := n + maxBits q n n 0

theorem quadratic (q n : Nat) : bits q n = 2*n*n + n*q + 3*n + 1 := by
  simp [bits,maxBits,cellBits,Nat.mul_add,Nat.add_mul,Nat.mul_succ,Nat.succ_mul]
  omega

variable {rank}

theorem arity (only : ∀ s, rank s = 0) (s) : rank s ≤ 0 := Nat.le_of_eq (only s)

theorem witness_size (only : ∀ s, rank s = 0) (W : Witness rank n) :
    ((witness rank n).pack W).length ≤ bits q n := by
  change ((Codec.bool.vec n).pack W.1 ++ (candidate rank n n).pack W.2).length ≤ _
  rw [List.length_append]
  have le := Codec.bool.vec_size (b := 1) (by intro; exact Nat.le_refl _) W.1
  rw [Nat.mul_one] at le
  exact Nat.add_le_add le (candidate_size rank (arity only) W.2)

def bitCheck (u : Mask n) (F : Family rank n m t) (w : Bits) : Bool :=
  match (witness rank n).exactly w with
  | some W => verify u W.1 F W.2.2
  | none => false

theorem bitCheck_size (only : ∀ s, rank s = 0)
    {u : Mask n} {F : Family rank n m t} {w : Bits} (ok : bitCheck u F w) :
    w.length ≤ bits q n := by
  unfold bitCheck at ok
  split at ok
  · rename_i W e
    rw [((witness rank n).exactly_iff ..).mp e]
    exact witness_size only W
  · contradiction

theorem bit_certificate (only : ∀ s, rank s = 0) (A : Alphabet rank) (u : Mask n)
    {F : Family rank n m t} {D C : Fin t → Constraint rank (Fin n)} (h : F.Represents D C) :
    HasPrefixAnswer (universal u) D C ↔ ∃ w : Bits, w.length ≤ bits q n ∧ bitCheck u F w := by
  rw [certificate only A u h]
  constructor
  · rintro ⟨v,k,le,B,ok⟩
    let W : Witness rank n := (v,⟨⟨k,Nat.lt_succ_of_le le⟩,B⟩)
    refine ⟨_,witness_size only W,?_⟩
    rw [bitCheck,((witness rank n).exactly_iff _ W).mpr rfl]
    exact ok
  · rintro ⟨w,_,ok⟩
    unfold bitCheck at ok
    split at ok
    · rename_i W _
      exact ⟨_,_,Nat.le_of_lt_succ W.2.1.isLt,_,ok⟩
    · contradiction

end JCA.Constants.Verifier
