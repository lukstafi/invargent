import JCA.RationalTrees.Propagation

namespace JCA.RationalTrees
open RationalReplay

variable {X Q : Type} {m : Monitor X} {l r : Q → T X} {v w : X → T X}
    {tr : Monitor X → Trace X} {x : T X}

/-- Any finite subterm graph omits all sufficiently late clock values. -/
theorem bounded (m : Monitor X) (i : Idx) (xs : List (T X)) :
    ∃ n, ∀ k ≥ n, time m false i k ∉ xs := by
  classical
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨n,h⟩ := ih
    by_cases occurs : ∃ d, time m false i d = a
    · obtain ⟨d,rfl⟩ := occurs
      refine ⟨n+d+1,?_⟩
      intro k le mem
      rcases List.mem_cons.mp mem with eq | tail
      · have := (time_inj eq).2.2.2; omega
      · exact h k (by omega) tail
    · refine ⟨n,?_⟩
      intro k le mem
      exact (List.mem_cons.mp mem).elim (fun eq => occurs ⟨k,eq⟩) (h k le)

open Rational.Tree (descendants descendants_child mem_descendants)

theorem Layer.hit {data tail mid : Idx → T X} (state : Layer tr m 0 data tail mid) :
    Hit tr m := by
  apply Classical.byContradiction
  intro no
  let root := entry m false 0 0 (data 0) (tail 0)
  have step (n : Nat) :
      ∃ d t u, Layer tr m n d t u ∧ entry m false 0 n (d 0) (t 0) ∈ descendants root := by
    induction n with
    | zero => exact ⟨_,_,_,state,mem_descendants root⟩
    | succ n ih =>
      obtain ⟨d,t,u,layer,mem⟩ := ih
      obtain ⟨q,y,z,h,eq⟩ := layer.next_layer no
      refine ⟨_,_,_,h,?_⟩
      rw [← eq]
      exact descendants_child mem ⟨3,by simp [arity]⟩
  obtain ⟨n,missing⟩ := bounded m 0 (descendants root)
  obtain ⟨_,_,_,_,mem⟩ := step n
  exact missing n (Nat.le_refl _) (descendants_child mem ⟨1,by simp [arity]⟩)

theorem confined (ports : SoundPorts l r tr)
    (check : Check (Generated l r) m x (tr m)) :
    ∃ j, Over (Palette m true j) x := by
  have state : Layer tr m 0 (leaf m false) (tr m).tail (tr m).mid := by
    exact ⟨pure_leaf m false,fun i j h => .of_check ports (check.forward i j h),
      fun i j h => .of_check ports (check.backward i j h)⟩
  obtain ⟨j,br,pure⟩ := state.hit
  exact ⟨j,payload_step (Related.of_check ports (check.cross j br)).symm pure⟩

/-- Every watched observation is a finite tree over the old alphabet,
    regardless of cycles among the other coordinates. -/
theorem sound (ports : SoundPorts l r tr)
    (checks : ∀ m, Check (Generated l r) m (watch v w m) (tr m)) :
    ∀ x, Old (v x) ∧ Old (w x) := by
  intro a
  have both (b : Bool) : Old (watch v w ⟨a,b,false⟩) := by
    obtain ⟨_,left⟩ := confined ports (checks ⟨a,b,false⟩)
    obtain ⟨_,right⟩ := confined ports (checks ⟨a,b,true⟩)
    exact palette_twins (by intro eq; cases eq) left right
  exact ⟨both false,both true⟩

end JCA.RationalTrees
