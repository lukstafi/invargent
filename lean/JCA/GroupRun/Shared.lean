import JCA.GroupRun.Counts

namespace JCA.GroupRun
open Groups
open Words (Signature Letter System Gate)
variable {S : Type} {rank : S → Nat} {n m : Nat} (s : Signature rank) (b : Letter rank)

theorem grouped_lower (n : Nat) : 4*portCount n ≤ (groupedRun s n).ticks := by
  simp only [groupedRun,DAG.Work.change]
  apply Loop.flat_min _ _ _ (fun i => width i + 1)
  intro i t
  simp only [groupRun]
  exact Nat.le_trans (Loop.map_min ..) (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..))

private theorem cubic (n : Nat) : n^3 ≤ 4*portCount n := by
  have h : n*n*n ≤ (n+2)*n*(n+1) := Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) (Nat.le_add_right ..)
  rw [← port_count] at h
  rw [Nat.pow_succ,Nat.pow_two]
  omega

theorem render_lower (gs : Array (Gate (Letter rank) (Fin m))) :
    (render s b gs).result.n^3 ≤ (render s b gs).ticks := by
  have := Nat.le_trans (cubic (m+gs.size)) (grouped_lower s _)
  simp only [render]
  omega

private theorem build_lower (ls : List (Gate (Letter rank) (Fin m))) :
    (buildRun s b ls).result.n^3 ≤ (buildRun s b ls).ticks :=
  Nat.le_trans (render_lower s b _) (Nat.le_add_left _ _)

/-- Even with maximal sharing of repeated signals, each port is visited
    to allocate a separate equation. -/
theorem shared_lower (es : System (Letter rank) (Fin m)) :
    (Direct.cells es + 1)^3 ≤ (run s b es).ticks := by
  have le : Direct.cells es + 1 ≤ (run s b es).result.n := by
    rw [group_count]
    unfold Direct.cells
    omega
  apply Nat.le_trans (Nat.pow_le_pow_left le _)
  simp only [run]
  exact Nat.le_trans (build_lower s b _) (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..))

end JCA.GroupRun
