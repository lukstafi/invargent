import JCA.OffsetRun.CoupledOptimal

namespace JCA.OffsetRun.Coupled
open Offsets Packing
variable {n : Nat}

private theorem repeat_index (f : Fin (n+1) → Fin n) :
    ∃ a b, a ≠ b ∧ f a = f b := by
  apply Classical.byContradiction
  intro miss
  have nd := Constants.nodup_ofFn (f := f) (fun a b h =>
    Classical.byContradiction fun e => miss ⟨a,b,e,h⟩)
  have len : (List.ofFn f).length ≤ (range n).length :=
    Thesis.Tuples.length_bound nd (fun i _ => visit i)
  simp [range] at len
  omega

/-- Omit the original zero port, now supplied by the origin. -/
def pushed (i : Fin n) (j : Fin (n+1)) : Port n :=
  ⟨j.val+1,by have := i.isLt; unfold count; omega⟩

def smallest (i : Fin n) (j : Fin (n+1)) := Short.label (Short.modulus n) i (pushed i j) - 1

theorem bounds (i : Fin n) (j : Fin (n+1)) :
    0 < smallest i j ∧ smallest i j ≤ Short.peak n := by
  have top := Short.bound i (pushed i j)
  have p := (Short.valid n).1
  have lower := Nat.mul_pos (show 0 < j.val+1 by omega)
    (Nat.mul_pos (by decide : 0 < 2)
      (Nat.mul_pos (show 0 < Short.modulus n by omega) (show 0 < Short.modulus n by omega)))
  unfold smallest
  constructor
  · simp only [Short.label,pushed,Nat.add_sub_cancel]
    exact Nat.lt_of_lt_of_le lower (Nat.le_add_right ..)
  · omega

private theorem offset (i : Fin n) (j : Fin (n+1)) :
    Short.label (Short.modulus n) i (pushed i j) = smallest i j + 1 :=
  Nat.sub_add_cancel (Nat.succ_pos _)

theorem fits_minimum (n : Nat) : Fits (smallest (n := n)) := by
  intro i z Y all
  let w := Short.label (n := n) (Short.modulus n)
  have fresh : Offsets.Fresh w := Short.fresh (Short.valid n).2.2 (Short.valid n).1
  have lifted (j) : ∃ x u, z + w i (pushed i j) = Y x + w x u := by
    rcases all j with ⟨x,e⟩|⟨x,u,e⟩
    · let zero : Port n := ⟨0,by unfold count; omega⟩
      have first : w x zero = 1 := by simp [w,zero,Short.label,Short.code]
      exact ⟨x,zero,by rw [first]; unfold w; rw [offset]; omega⟩
    · exact ⟨x,pushed x u,by unfold w; rw [offset,offset]; omega⟩
  obtain ⟨f,h⟩ := Classical.skolem.mp lifted
  obtain ⟨a,b,ne,e⟩ := repeat_index f
  obtain ⟨u,l⟩ := h a
  obtain ⟨v,r⟩ := h b
  rw [e] at l
  have diff : pushed i a ≠ pushed i b := by
    intro same
    have eq := congrArg Fin.val same
    exact ne (Fin.ext (Nat.succ.inj eq))
  obtain ⟨group,left,_⟩ := fresh.pair (i := i) (x := f b) (u := u) (v := v) diff (by omega)
  rw [← group,← left] at l
  omega

theorem small_upper (n : Nat) :
    Coverage.cost (smallest (n := n)) (range (n+1)) ≤ 446988*n^5 := by
  apply Nat.le_trans (grid_bound (w := smallest (n := n)) _ (fun i j => (bounds i j).2))
  rw [range,List.length_ofFn]
  by_cases e : n = 0
  · simp [e]
  have le : count n ≤ 3*n := by unfold count; omega
  have cap : Short.cap n ≤ 193*n := by unfold Short.cap count; omega
  have top : Short.peak n ≤ 3*n*(2*((193*n)*(193*n))) :=
    Nat.mul_le_mul le (Nat.mul_le_mul_left _ (Nat.mul_le_mul cap cap))
  refine Nat.le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul (by omega : n+1 ≤ 2*n) top))
    (Nat.le_of_eq ?_)
  rw [show 446988 = 2*3*2*193*193 from rfl,
    show n^5 = n*n*(n*n)*n by rw [← Nat.pow_two n,← Nat.pow_add,Nat.pow_succ]]
  ac_rfl

end JCA.OffsetRun.Coupled
