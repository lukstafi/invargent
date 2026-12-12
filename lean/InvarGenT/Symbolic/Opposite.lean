import InvarGenT.Symbolic.Terms

namespace InvarGenT.Symbolic.SortModel
variable {M : SortModel}

def others (l r : Term M) (ps : List (Test M)) :=
  ps.filter fun a => a != Test.le l r && a != Test.le r l

/-- Keep the orientation of the first comparison. Delete all copies
    of both inequalities represented by the new equality. -/
def opposite : List (Test M) → List (Test M)
  | [] => []
  | .eq l r :: ps => .eq l r :: opposite ps
  | .le l r :: ps =>
    if l ≠ r ∧ Test.le r l ∈ ps then .eq l r :: opposite (others l r ps)
    else .le l r :: opposite ps
termination_by ps => ps.length
decreasing_by
  all_goals first | exact Nat.lt_succ_self _ | exact Nat.lt_succ_of_le (List.length_filter_le ..)

variable (w : M.World) (ρ : Name → M.V)

theorem combine (l r : Term M) (ps : List (Test M)) (h : Test.le r l ∈ ps) :
    (∀ a ∈ Test.eq l r :: others l r ps, a.holds w ρ) ↔
      ∀ a ∈ Test.le l r :: ps, a.holds w ρ := by
  rw [List.forall_mem_cons,List.forall_mem_cons]
  constructor
  · rintro ⟨e,rest⟩
    change l.eval w ρ = r.eval w ρ at e
    have f : (Test.le l r).holds w ρ := by rw [Test.holds,e]; exact M.refl _
    have g : (Test.le r l).holds w ρ := by rw [Test.holds,e]; exact M.refl _
    refine ⟨f,fun a m => ?_⟩
    by_cases eq : a = Test.le l r
    · exact eq.symm ▸ f
    by_cases rev : a = Test.le r l
    · exact rev.symm ▸ g
    exact rest _ (List.mem_filter.mpr ⟨m,by simp [eq,rev]⟩)
  · rintro ⟨le,rest⟩
    exact ⟨M.antisymm _ _ le (rest _ h),fun a m => rest a (List.mem_filter.mp m).1⟩

theorem opposite_iff (ps : List (Test M)) :
    (∀ a ∈ opposite ps, a.holds w ρ) ↔ ∀ a ∈ ps, a.holds w ρ := by
  induction ps using opposite.induct with
  | case1 => rw [opposite]
  | case2 l r ps ih => rw [opposite,List.forall_mem_cons,ih,List.forall_mem_cons]
  | case3 l r ps ok ih =>
    rw [opposite,if_pos ok,List.forall_mem_cons,ih,← List.forall_mem_cons]
    exact combine w ρ l r ps ok.2
  | case4 l r ps no ih =>
    rw [opposite,if_neg no,List.forall_mem_cons,ih,List.forall_mem_cons]

end InvarGenT.Symbolic.SortModel
