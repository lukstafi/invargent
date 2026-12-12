import JCA.OffsetRun.Topology
import JCA.OffsetRun.WorkLower

namespace JCA.OffsetRun
open Words Monadic

variable {S T I : Type} {rank : S → Nat} {target : T → Nat} {n : Nat}
    [DecidableEq S] [DecidableEq I] [Subsingleton (Letter rank)]
    (s : Signature target) (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n))

private theorem pair_bind {X Y : Type} {x : X} {a b c : Nat}
    (r : DAG.Run x a) (f : X → Y) (t : ∀ y, y = x → DAG.Run (f y) b)
    (h : a+b ≤ c) :
    BitRun.record ((r.bind f t).weaken h) =
      let u := BitRun.record (t r.result r.correct)
      (u.1,r.ticks+u.2) := rfl

private theorem pair_weaken {X : Type} {x : X} {a b : Nat}
    (r : DAG.Run x a) (h : a ≤ b) :
    BitRun.record (r.weaken h) = BitRun.record r := rfl

private theorem route_min {l k : Nat} {cs : ThreeSAT.Formula Nat}
    (r : DAG.Run cs (BitRun.total l)) (size : cs.length ≤ Direct.satBound 1 * (l+1)^5)
    (le : k ≤ cs.length) (symbols : List T) :
    let out := BitRun.record (route s r size)
    6*(62*k+1)^8 ≤ out.2 ∧ (62*k+1)^8 ≤ out.1.size symbols := by
  have count : k ≤ r.result.length := by rw [r.correct]; exact le
  have pow := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 62 count) 1) 8
  have ticks := Nat.le_trans (Nat.mul_le_mul_left 6 pow) (sat_lower s r.result)
  unfold route
  rw [pair_bind]
  simp only [pair_weaken,← show satExecute s r.result = BitRun.record (satRun s r.result) from rfl]
  exact ⟨Nat.le_trans ticks (Nat.le_add_left ..),
    Nat.le_trans pow (written_lower s r.result symbols)⟩

/-- The front end enumerates all vertex pairs for every insertion.
    All those clauses reach the offset encoder, regardless of polarity. -/
theorem prefix_lower (symbols : List T) :
    let h := 62*(296*(is.length * n^4)) + 1
    let out := prefixExecute s U mono alphabet is D C
    6*h^8 ≤ out.2 ∧ h^8 ≤ out.1.size symbols := by
  exact route_min s (BitRun.run U mono alphabet is D C) (Direct.sat_size ..)
    (FrontSize.clauses_lower U mono alphabet is D C) symbols

theorem forty (same : is.length = n) (symbols : List T) :
    let out := prefixExecute s U mono alphabet is D C
    6*n^40 ≤ out.2 ∧ n^40 ≤ out.1.size symbols := by
  have le : n^5 ≤ 62*(296*(is.length * n^4)) + 1 := by
    rw [same,Nat.pow_succ,Nat.mul_comm (n^4)]
    omega
  have pow := Nat.pow_le_pow_left le 8
  rw [← Nat.pow_mul] at pow
  obtain ⟨ticks,size⟩ := prefix_lower s U mono alphabet is D C symbols
  exact ⟨Nat.le_trans (Nat.mul_le_mul_left 6 pow) ticks,Nat.le_trans pow size⟩

end JCA.OffsetRun
