import InvarGenT.Shared.Intervals

namespace InvarGenT.Runtime.Shared.Service

/-- Each nonzero key permits a whole segment. Every segment contains
    zero. Keys with opposite signs pin the result down to zero. -/
def segment : Service :=
  ⟨(· ≠ 0), fun k z => min 0 k ≤ z ∧ z ≤ max 0 k⟩

theorem segments : segment.Intervals ∧ segment.Possible := by
  constructor
  · rintro k _ a b x ⟨lo,_⟩ ⟨_,hi⟩ ax xb
    exact ⟨Int.le_trans lo ax,Int.le_trans xb hi⟩
  · exact ⟨0, fun k _ => ⟨Int.min_le_left ..,Int.le_max_left ..⟩⟩

theorem both : segment.Certificate [-1,1] := by
  refine ⟨by decide,by simp [segment],fun z all => ?_⟩
  have lo : min 0 (1 : Int) ≤ z := (all 1 (by simp)).1
  have hi : z ≤ max 0 (-1 : Int) := (all (-1) (by simp)).2
  omega

theorem no_single (inv c) :
    ¬Typed inv c segment.globals segment.client (.int 0) := by
  intro ok
  obtain ⟨k,pre,all⟩ := (segment.original _ _).mp ok
  exact pre (all k ⟨Int.min_le_right ..,Int.le_max_right ..⟩)

theorem strict :
    segment.Safe ∧ ¬Typed weak false segment.globals segment.client (.int 0) :=
  ⟨segment.sound (segment.certified both),no_single _ _⟩

/-- A common return exists here, but the postconditions are disconnected. -/
def ray : Service := ⟨fun k => 0 < k,fun k z => z = 0 ∨ k ≤ z⟩

/-- The same example without a common return has convex postconditions. -/
def empty : Service := ⟨fun k => 0 < k,fun k z => k ≤ z⟩

theorem rayFacts : ray.Safe ∧ ray.Possible := by
  refine ⟨ray.exact_test.mpr ⟨⟨1,show (0 : Int) < 1 by decide⟩,fun z all => ?_⟩,
    ⟨0,fun _ _ => Or.inl rfl⟩⟩
  have h : z = 0 ∨ max 1 (z+1) ≤ z := all (max 1 (z+1)) (show (0 : Int) < _ by omega)
  omega

theorem emptyFacts : empty.Safe ∧ empty.Intervals ∧ ¬empty.Possible := by
  have bad (z : Int) (all : ∀ k, empty.pre k → empty.post k z) : False := by
    have h : max 1 (z+1) ≤ z := all (max 1 (z+1)) (show (0 : Int) < _ by omega)
    omega
  exact ⟨empty.exact_test.mpr ⟨⟨1,show (0 : Int) < 1 by decide⟩,fun z all => (bad z all).elim⟩,
    fun _ _ _ _ _ l _ ax _ => Int.le_trans l ax,fun ⟨z,all⟩ => bad z all⟩

theorem large (ks : List Int) : ∃ z : Int, 0 < z ∧ ∀ k ∈ ks, k ≤ z := by
  induction ks with
  | nil => exact ⟨1,by decide,by simp⟩
  | cons x xs ih =>
    obtain ⟨z,pos,upper⟩ := ih
    exact ⟨max x z,by omega,List.forall_mem_cons.mpr
      ⟨Int.le_max_left ..,fun k m => Int.le_trans (upper k m) (Int.le_max_right ..)⟩⟩

theorem infinite (ks : List Int) : ¬ray.Certificate ks ∧ ¬empty.Certificate ks := by
  obtain ⟨z,pos,upper⟩ := large ks
  constructor
  · intro h
    have := h.2.2 z (fun k m => .inr (upper k m))
    omega
  · intro h
    have := h.2.2 z upper
    omega

end InvarGenT.Runtime.Shared.Service
