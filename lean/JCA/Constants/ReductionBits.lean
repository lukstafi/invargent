import JCA.Constants.Index
import JCA.Constants.Size

namespace JCA.Constants.Verifier
open DAG Colouring

variable {q n m k : Nat} {rank : Fin q → Nat}
    (only : ∀ s, rank s = 0) (K : Pair rank) (G : Colouring.Graph n m)

def graphBits (k : Nat) (U : Names k n → Prop) [DecidablePred U] : Bits :=
  encode (rows m) (K.D G k) (K.C k n) only U

theorem graph_iff (k : Nat) (U : Names k n → Prop) [DecidablePred U] :
    Language rank (graphBits only K G k U) ↔ Uses G k ∧ ∀ v, ¬ U (vertex k v) :=
  (encoded_prefix _ _ _ only K.alphabet mem_rows U).trans (K.prefix_reduction G U)

theorem three_iff :
    Language rank (graphBits only K G 3 (fun _ => False)) ↔ G.Colourable :=
  (encoded_plain _ _ _ only K.alphabet mem_rows).trans (K.three_colours G)

theorem graph_size (k : Nat) (U : Names k n → Prop) [DecidablePred U] :
    (graphBits only K G k U).length ≤
      sourceBits q (k+n) (k+n+q) (m+2) (n+k+2*m) n := by
  have h := source_size only U (index (rows m) (K.D G k)) (index (rows m) (K.C k n))
  obtain ⟨d,c,_⟩ := K.sizes G k
  unfold equationsIn at d c
  refine Nat.le_trans h (Nat.le_of_eq ?_)
  rw [count_index,count_index,num_rows,d,c]

theorem source_degree {q n m t d c l : Nat} (hq : q ≤ l) (hn : n ≤ l) (hm : m ≤ l)
    (ht : t ≤ l+2) (hd : d ≤ l+l) (hc : c ≤ l) :
    sourceBits q n m t d c ≤ 9*(l+1)^2 := by
  refine Nat.le_trans (show _ ≤ sourceBits l l l (l+2) (l+l) l from ?_) ?_
  · simp only [sourceBits,cellBits,Nat.zero_mul]
    repeat' first | assumption | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul
  · simp only [sourceBits,cellBits,Nat.zero_mul,Nat.pow_two,Nat.mul_add,Nat.add_mul,
      Nat.mul_one,Nat.one_mul]
    omega

theorem graph_degree (k : Nat) (U : Names k n → Prop) [DecidablePred U] :
    (graphBits only K G k U).length ≤ 9*(q+k+n+m+1)^2 :=
  Nat.le_trans (graph_size only K G k U)
    (source_degree (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

end JCA.Constants.Verifier
