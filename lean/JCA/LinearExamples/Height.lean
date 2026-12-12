import JCA.LinearExamples.Verify

namespace JCA.LinearExamples
open Pattern Certificate
variable {S B : Type} {rank : S → Nat} {n m r : Nat}
    {D C : Constraint rank (Fin n)} {U : Fin n → Prop}
    {es : Samples rank (Fin n) B} {P : Tuple rank n m} {η : Inputs rank m}

open Decision

theorem graph_height {X : Type} {ts : List (Pattern rank X)} (cl : Closed ts)
    {p : Pattern rank X} (mem : p ∈ ts) :
    Decision.height p ≤ ts.length := by
  classical
  suffices ∀ ss : List (Pattern rank X),
      (∀ t ∈ ts, Decision.height t ≤ Decision.height p → t ∈ ss) →
      Decision.height p ≤ ss.length from this ts (fun _ mt _ => mt)
  induction p with
  | hole x =>
    intro ss all
    exact List.length_pos_of_mem (all _ mem (Nat.le_refl _))
  | node g args ih =>
    intro ss all
    have h := all _ mem (Nat.le_refl _)
    have pos := List.length_pos_of_mem h
    rw [Decision.height]
    suffices (List.ofFn fun i => Decision.height (args i)).foldr max 0 ≤ ss.length - 1 by omega
    rw [← List.length_erase_of_mem h]
    apply max_le
    intro v mv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mv
    apply ih i (cl mem i)
    intro t mt lt
    have below : Decision.height t < Decision.height (node g args) := by
      rw [Decision.height]
      exact Nat.lt_succ_of_le (Nat.le_trans lt (le_max (List.mem_ofFn.mpr ⟨i,rfl⟩)))
    exact (List.mem_erase_of_ne (fun eq => Nat.ne_of_lt below (congrArg _ eq))).mpr
      (all t mt (Nat.le_of_lt below))

def Fits (P : Tuple rank n m) (k : Nat) := ∀ i, Decision.height (P i) ≤ k

theorem Shared.fits {k : Nat} (h : Shared P k) : Fits P k := by
  obtain ⟨ts,cl,all,len⟩ := h
  exact fun i => Nat.le_trans (graph_height cl (all i)) len

def pool (rank : S → Nat) (letters : List S) (n m k : Nat) :=
  tuples n (fun _ => terms rank letters (names m) k)

theorem pool_iff {letters : List S} (all : ∀ s, s ∈ letters) (k : Nat) :
    P ∈ pool rank letters n m k ↔ Fits P k := by
  simp [pool,mem_terms all,Fits,height_iff]

end JCA.LinearExamples
