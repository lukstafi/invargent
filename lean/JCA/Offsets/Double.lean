import JCA.Offsets.Lower

namespace JCA.Offsets.Double
open Words Certificate
variable {S B : Type} {rank : S → Nat} (n : Nat)

def gates : List (Gate Unit (Fin (n+2))) :=
  .unit (Fin.last (n+1)) :: .letter () (Fin.last (n+1)) (Fin.castSucc 0) ::
    (LowerRun.indices n).map fun i =>
      .product i.castSucc.castSucc i.castSucc.castSucc i.succ.castSucc

theorem length : (gates n).length = n+2 := by simp [gates]

def values : Fin (n+2) → Nat :=
  Fin.lastCases (motive := fun _ => Nat) 0 fun i => 2^i.val

theorem unique (l : Fin (n+2) → Nat) :
    (∀ i, arithmetic l ((gates n).get i)) ↔ l = values n := by
  have each : (∀ i, arithmetic l ((gates n).get i)) ↔ ∀ g ∈ gates n, arithmetic l g := by
    constructor
    · intro f g h
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
      exact f i
    · exact fun f i => f _ (List.get_mem ..)
  rw [each]
  simp only [gates,List.forall_mem_cons,List.forall_mem_map,LowerRun.covered,
    forall_const,arithmetic]
  constructor
  · rintro ⟨nil,start,step⟩
    funext x
    induction x using Fin.lastCases with
    | last => rw [nil,values,Fin.lastCases_last]
    | cast i =>
      rw [values,Fin.lastCases_castSucc]
      induction i using Fin.induction with
      | zero => rw [← start,nil]; rfl
      | succ i ih => rw [← step,ih,Fin.val_succ,Nat.pow_succ,Nat.mul_two]; rfl
  · rintro rfl
    simp only [values,Fin.lastCases_last,Fin.lastCases_castSucc,Fin.val_succ,Fin.val_zero,
      Nat.pow_succ,Nat.mul_two,Nat.pow_zero]
    exact ⟨trivial,trivial,fun _ => rfl⟩

variable (s : Signature rank)

theorem yes : (build s (gates n)).Yes :=
  forward s _ (values n) ((unique n _).mpr rfl)

theorem forced (mono : Monadic.Mono rank)
    {E : Constraint rank (Wire (build s (gates n)).n ⊕ B)} {nodes}
    (closed : Closed nodes) (written : Contains nodes E)
    (answer : Answers (build s (gates n)).d (build s (gates n)).c (projects E)) :
    2^n ≤ (nodes.filter built).length := by
  obtain ⟨l,h,le⟩ := bounded s mono (gates n).get closed written answer
  rw [(unique n l).mp h] at le
  simpa only [values,Fin.lastCases_castSucc,Fin.val_last] using le (Fin.last n).castSucc

end JCA.Offsets.Double
