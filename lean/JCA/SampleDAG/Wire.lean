import JCA.SampleDAG.Input
import JCA.DAG.MachineRun

namespace JCA.SampleDAG
open LinearExamples
open DAG (Mask Problem Bits Codec Reader cell cellBits fits)
open DAG.Codec (index)

variable {q n m w k K r : Nat} (rank : Fin q → Nat)

/-- The domain of input gates is the parameter namespace. The number
    of roots is the length of the original prefix. -/
def schemeCode (n m k : Nat) : Codec (Scheme rank n m k) :=
  (Codec.sigma (γ := fun _ => Vector (Fin k) n) ((cell rank m k).vec k)
    (fun _ => (index k).vec n)).via
    (fun p => ⟨p.1,p.2⟩) (fun p => ⟨p.nodes,p.roots⟩)
    (fun _ => rfl) (fun _ => rfl)

abbrev Witness (n m K : Nat) := Σ k : Fin (K+1), Scheme rank n m k.val

def witnessCode (n m K : Nat) : Codec (Witness rank n m K) :=
  Codec.sigma (index (K+1)) fun k => schemeCode rank n m k.val

def readScheme (n m k : Nat) : Reader (schemeCode rank n m k).read Reader.planRate :=
  Reader.via (Reader.sigma (Reader.readTable rank m k) (fun _ => Reader.pointers k n))

def readWitness (n m K : Nat) :
    Reader (witnessCode rank n m K).read Reader.witnessRate :=
  Reader.sigma (Reader.index (K+1)) fun k => readScheme rank n m k.val

def limit (q n m K r : Nat) := K + 1 + (K * cellBits q m K r + n*K)

theorem limit_mono {q' n' m' K' r' : Nat} (hq : q ≤ q') (hn : n ≤ n') (hm : m ≤ m')
    (hk : K ≤ K') (hr : r ≤ r') :
    limit q n m K r ≤ limit q' n' m' K' r' := by
  simp only [limit,cellBits]
  repeat' first | assumption | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem scheme_length (arity : ∀ g, rank g ≤ r) (le : k ≤ K) (B : Scheme rank n m k) :
    ((schemeCode rank n m k).pack B).length ≤ K * cellBits q m K r + n*K := by
  change (((cell rank m k).vec k).pack B.nodes ++ ((index k).vec n).pack B.roots).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add
    (Nat.le_trans ((cell rank m k).vec_size (DAG.cell_size rank arity le) B.nodes)
      (Nat.mul_le_mul_right _ le))
    (Nat.le_trans ((index k).vec_size Codec.index_size B.roots) (Nat.mul_le_mul_left _ le))

theorem witness_length (arity : ∀ g, rank g ≤ r) (W : Witness rank n m K) :
    ((witnessCode rank n m K).pack W).length ≤ limit q n m K r := by
  change ((index (K+1)).pack W.1 ++ (schemeCode rank n m W.1.val).pack W.2).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add (Codec.index_size W.1) (scheme_length rank arity (Nat.le_of_lt_succ W.1.isLt) _)

variable {rank}

def parseCheck (u : Mask n) (Q : Problem rank n w) (rows : List (Sample rank n))
    (m K : Nat) (s : Bits) :=
  match (witnessCode rank n m K).exactly s with
  | some B => check u Q rows B.2
  | none => false

def accepts (r : Nat) (u : Mask n) (Q : Problem rank n w) (rows : List (Sample rank n))
    (s : Bits) :=
  let v := mass rows
  let K := bound n w v r
  fits (limit q n (n+v) K r) s && parseCheck u Q rows (n+v) K s

/-- Exact acceptance of a bit tape. In particular a valid prefix of
    the tape never excuses trailing data. -/
theorem accepts_iff (arity : ∀ g, rank g ≤ r) (u : Mask n)
    (Q : Problem rank n w) (rows : List (Sample rank n)) (s : Bits) :
    let m := n + mass rows
    let K := bound n w (mass rows) r
    accepts r u Q rows s ↔
      ∃ B : Witness rank n m K, s = (witnessCode rank n m K).pack B ∧ check u Q rows B.2 := by
  intro m K
  change (fits _ s && parseCheck u Q rows m K s) = true ↔ _
  rw [Bool.and_eq_true, DAG.fits_iff,parseCheck]
  constructor
  · rintro ⟨_,h⟩
    split at h
    · rename_i W eq
      exact ⟨W,((witnessCode rank n m K).exactly_iff ..).mp eq,h⟩
    · contradiction
  · rintro ⟨W,rfl,h⟩
    rw [((witnessCode rank n m K).exactly_iff _ W).mpr rfl]
    exact ⟨witness_length rank arity _,h⟩

theorem tape_iff (arity : ∀ g, rank g ≤ r) (u : Mask n)
    (Q : Problem rank n w) (rows : List (Sample rank n)) :
    Admits u Q rows r ↔ ∃ s, accepts r u Q rows s := by
  constructor
  · rintro ⟨k,le,B,h⟩
    exact ⟨_,(accepts_iff arity u Q rows _).mpr ⟨⟨⟨k,Nat.lt_succ_of_le le⟩,B⟩,rfl,h⟩⟩
  · rintro ⟨s,h⟩
    obtain ⟨W,_,ok⟩ := (accepts_iff arity u Q rows s).mp h
    exact ⟨_,Nat.le_of_lt_succ W.1.isLt,W.2,ok⟩

end JCA.SampleDAG
